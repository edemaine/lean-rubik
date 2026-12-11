module

public import Rubik.FlatFourChoiceCover
import Mathlib.Tactic

/-! A stock of fixed-size tables suffices for the four-choice pass. Cardinalities
are bounded jointly over all allocations of bits to the blocks. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.BlockTable

open Finset

def blockSize : ℕ := 204160

abbrev Request := Fin blockSize → Finset (Fin 16)
abbrev Mask := Fin blockSize → Fin 16
abbrev Tag := Fin (2 * blockSize + 1)

def supported (r : Request) : Prop :=
  ∀ i, (r i).card ∈ ({7, 9, 13, 16} : Finset ℕ)

instance (r : Request) : Decidable (supported r) :=
  Fintype.decidableForallFintype

def score (r : Request) : ℕ := ∑ i, weight (r i)

def bits (r : Request) : ℕ := (score r + 9999) / 10000

private theorem score_le (r : Request) : score r ≤ blockSize * 11927 := by
  unfold score
  calc
    _ ≤ ∑ _ : Fin blockSize, 11927 := sum_le_sum fun i _ => by
      unfold weight
      split <;> (try split) <;> (try split) <;> omega
    _ = _ := by simp

def tag (r : Request) : Tag :=
  ⟨bits r, by
    have h := score_le r
    unfold bits
    omega⟩

private theorem score_le_bits (r : Request) : score r ≤ bits r * 10000 := by
  unfold bits
  omega

noncomputable def bank (k : Tag) : Finset Mask :=
  (exists_palette_for_bits (Fin blockSize) k.val).choose

theorem bank_spec (k : Tag) :
    (bank k).card ≤ 2 ^ k.val * (16 * blockSize + 1) ∧
      ∀ r : Request, 16 ^ blockSize ≤ 2 ^ k.val * ∏ i, (r i).card →
        ∃ a ∈ bank k, ∀ i, a i ∈ r i := by
  simpa only [bank, Fintype.card_fin] using (exists_palette_for_bits (Fin blockSize) k.val).choose_spec

theorem exists_match (r : Request) (h : supported r) : ∃ a ∈ bank (tag r), ∀ i, a i ∈ r i :=
  (bank_spec (tag r)).2 r (by
    simpa only [tag, Fintype.card_fin] using match_bound r (bits r) h (score_le_bits r))

/-- A lookup indexed by one block request, on a space independent of cube size. -/
noncomputable def lookup (r : Request) : Mask :=
  if h : supported r then (exists_match r h).choose else fun _ => 0

theorem lookup_spec (r : Request) (h : supported r) :
    lookup r ∈ bank (tag r) ∧ ∀ i, lookup r i ∈ r i := by
  simp only [lookup, dite_eq_left h]
  exact (exists_match r h).choose_spec

private theorem tags_sum_le {L U : ℕ} (r : Fin L → Request)
    (h : (∑ b, score (r b)) ≤ U * 10000) :
    (∑ b, (tag (r b)).val) ≤ U + L := by
  have hb (b : Fin L) : (tag (r b)).val * 10000 ≤ score (r b) + 9999 := by
    change bits (r b) * 10000 ≤ _
    exact Nat.div_mul_le_self _ _
  have hh := sum_le_sum (s := (univ : Finset (Fin L))) fun b _ => hb b
  rw [← sum_mul, sum_add_distrib] at hh
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hh
  omega

/-- The mask tuple for each good column uses one fixed lookup per block.
The bound includes every possible distribution of the bit budget over the blocks. -/
theorem lookup_image_le {J : Type*} {L U : ℕ} (s : Finset J) (r : J → Fin L → Request)
    (hs : ∀ j ∈ s, ∀ b, supported (r j b))
    (hw : ∀ j ∈ s, (∑ b, score (r j b)) ≤ U * 10000) :
    (s.image fun j b => lookup (r j b)).card ≤ 2 ^ (U + 42 * L) := by
  classical
  let tags := (univ : Finset (Fin L → Tag)).filter fun ts => (∑ b, (ts b).val) ≤ U + L
  let family (ts : Fin L → Tag) : Finset (Fin L → Mask) :=
    Fintype.piFinset fun b => bank (ts b)
  have hsub : (s.image fun j b => lookup (r j b)) ⊆ tags.biUnion family := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    refine mem_biUnion.mpr ⟨fun b => tag (r j b), mem_filter.mpr ⟨mem_univ _, tags_sum_le _ (hw j hj)⟩, ?_⟩
    exact Fintype.mem_piFinset.mpr fun b => (lookup_spec (r j b) (hs j hj b)).1
  have ht : tags.card ≤ 2 ^ (19 * L) := by
    calc
      _ ≤ (univ : Finset (Fin L → Tag)).card := card_filter_le _ _
      _ = (2 * blockSize + 1) ^ L := by simp
      _ ≤ (2 ^ 19) ^ L := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [pow_mul]
  have hf (ts : Fin L → Tag) (h : ts ∈ tags) : (family ts).card ≤ 2 ^ (U + L + 22 * L) := by
    change (Fintype.piFinset fun b => bank (ts b)).card ≤ _
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ b, 2 ^ (ts b).val * 2 ^ 22 := by
        apply prod_le_prod
        intro b _
        exact (bank_spec _).1.trans (Nat.mul_le_mul_left _ (by decide))
      _ = 2 ^ ((∑ b, (ts b).val) + 22 * L) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, card_univ, Fintype.card_fin,
          ← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right (mem_filter.mp h).2 _)
  calc
    _ ≤ (tags.biUnion family).card := card_le_card hsub
    _ ≤ ∑ ts ∈ tags, (family ts).card := card_biUnion_le
    _ ≤ ∑ _ ∈ tags, 2 ^ (U + L + 22 * L) := sum_le_sum hf
    _ ≤ 2 ^ (19 * L) * 2 ^ (U + L + 22 * L) := by
      simp only [sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ ht
    _ = _ := by rw [← pow_add]; congr 1; omega

def blocks (u : ℕ) : ℕ := (wide u + (blockSize - 1)) / blockSize

theorem capacity (u : ℕ) : wide u ≤ blocks u * blockSize := by
  unfold blocks blockSize wide
  omega

theorem lookup_image_wide_le {J : Type*} {u : ℕ} (hu : 64 ≤ u)
    (s : Finset J) (r : J → Fin (blocks u) → Request)
    (hs : ∀ j ∈ s, ∀ b, supported (r j b))
    (hw : ∀ j ∈ s, (∑ b, score (r j b)) ≤ 99966 * u * 10000) :
    (s.image fun j b => lookup (r j b)).card ≤ 2 ^ dense u := by
  refine (lookup_image_le s r hs hw).trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold dense blocks blockSize wide
  omega

end Rubik.Flat.FourChoice.BlockTable
