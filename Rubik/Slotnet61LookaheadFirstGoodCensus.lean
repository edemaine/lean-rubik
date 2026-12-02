module

public import Rubik.Slotnet61LookaheadRectangles
public import Rubik.PackedChoosePlane
import Mathlib.Tactic

/-! Finite census formulas for the two-finalist rule and the packed tail
splitter shared across all coarse mask pairs. -/

public section

open Finset

namespace Rubik.Cube.Slotnet61.Lookahead

/-- Bad palettes for the three finishers, in input coordinates. -/
structure FinisherBadSets (A B C : Type*) where
  first : Finset A
  left : Finset B
  right : Finset C

variable {A B C : Type*}
  [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]

@[expose] def FinisherBadSets.good (a : FinisherBadSets A B C) : Finset (A × B × C) :=
  a.firstᶜ ×ˢ (a.leftᶜ ×ˢ a.rightᶜ)

@[expose] def secondWinners (a b : FinisherBadSets A B C) : Finset (A × B × C) :=
  b.good \ a.good

def splitterCensus (a b : FinisherBadSets A B C) (first second : Bool) : Nat :=
  (if first then Fintype.card (A × B × C) - (secondWinners a b).card else 0) +
    (if second then (secondWinners a b).card else 0)

theorem splitterCensus_eq (a b : FinisherBadSets A B C) (first second : Bool) :
    (univ.filter fun x : A × B × C =>
        if x ∈ secondWinners a b then second else first).card =
      splitterCensus a b first second := by
  let t := secondWinners a b
  have ht : t ⊆ univ := subset_univ _
  change (univ.filter fun x : A × B × C => if x ∈ t then second else first).card = _
  unfold splitterCensus
  change _ = (if first then Fintype.card (A × B × C) - t.card else 0) + (if second then t.card else 0)
  cases first <;> cases second
  · simp
  · simp
  · have he : (univ.filter fun x : A × B × C => if x ∈ t then false else true) = univ \ t := by
      ext x
      by_cases hx : x ∈ t <;> simp [hx]
    rw [he, card_sdiff_of_subset ht, card_univ]
    rfl
  · have h : t.card ≤ Fintype.card (A × B × C) := by
      simpa using card_le_card ht
    simp only [ite_self, ite_true, filter_true, card_univ]
    exact (Nat.sub_add_cancel h).symm

theorem firstFinisherFailures (a b : FinisherBadSets A B C) :
    (univ.filter fun x : A × B × C =>
      if x ∈ secondWinners a b then x.1 ∈ b.first else x.1 ∈ a.first).card =
      ((a.first ×ˢ (univ ×ˢ univ)) \ b.good).card := by
  congr 1
  ext ⟨x, y, z⟩
  simp only [mem_filter, mem_univ, true_and, secondWinners, FinisherBadSets.good,
    mem_sdiff, mem_product, mem_compl]
  by_cases hx : x ∈ a.first <;> by_cases hy : x ∈ b.first <;> simp [hx, hy]

theorem leftFinisherFailures (a b : FinisherBadSets A B C) :
    (univ.filter fun x : A × B × C =>
      if x ∈ secondWinners a b then x.2.1 ∈ b.left else x.2.1 ∈ a.left).card =
      ((univ ×ˢ (a.left ×ˢ univ)) \ b.good).card := by
  congr 1
  ext ⟨x, y, z⟩
  simp only [mem_filter, mem_univ, true_and, secondWinners, FinisherBadSets.good,
    mem_sdiff, mem_product, mem_compl]
  by_cases hx : y ∈ a.left <;> by_cases hy : y ∈ b.left <;> simp [hx, hy]

theorem rightFinisherFailures (a b : FinisherBadSets A B C) :
    (univ.filter fun x : A × B × C =>
      if x ∈ secondWinners a b then x.2.2 ∈ b.right else x.2.2 ∈ a.right).card =
      ((univ ×ˢ (univ ×ˢ a.right)) \ b.good).card := by
  congr 1
  ext ⟨x, y, z⟩
  simp only [mem_filter, mem_univ, true_and, secondWinners, FinisherBadSets.good,
    mem_sdiff, mem_product, mem_compl]
  by_cases hx : z ∈ a.right <;> by_cases hy : z ∈ b.right <;> simp [hx, hy]

/-- A tracked decision is either a fixed splitter bit for each finalist, or
a test of the selected finalist's finisher. -/
inductive CensusDecision where
  | splitter (first second : Bool)
  | firstFinisher
  | leftFinisher
  | rightFinisher

@[expose] def FinisherBadSets.event (a b : FinisherBadSets A B C)
    (decision : CensusDecision) (p : A × B × C) : Bool :=
  let second := decide (p ∈ secondWinners a b)
  match decision with
  | .splitter x y => if second then y else x
  | .firstFinisher => if second then decide (p.1 ∈ b.first) else decide (p.1 ∈ a.first)
  | .leftFinisher => if second then decide (p.2.1 ∈ b.left) else decide (p.2.1 ∈ a.left)
  | .rightFinisher => if second then decide (p.2.2 ∈ b.right) else decide (p.2.2 ∈ a.right)

def FinisherBadSets.count (a b : FinisherBadSets A B C) : CensusDecision → Nat
  | .splitter first second => splitterCensus a b first second
  | .firstFinisher => ((a.first ×ˢ (univ ×ˢ univ)) \ b.good).card
  | .leftFinisher => ((univ ×ˢ (a.left ×ˢ univ)) \ b.good).card
  | .rightFinisher => ((univ ×ˢ (univ ×ˢ a.right)) \ b.good).card

theorem FinisherBadSets.count_eq (a b : FinisherBadSets A B C) (d : CensusDecision) :
    (univ.filter (fun p => a.event b d p)).card = a.count b d := by
  cases d with
  | splitter x y => simpa [FinisherBadSets.event, FinisherBadSets.count] using splitterCensus_eq a b x y
  | firstFinisher =>
    simpa [FinisherBadSets.event, FinisherBadSets.count] using firstFinisherFailures a b
  | leftFinisher =>
    simpa [FinisherBadSets.event, FinisherBadSets.count] using leftFinisherFailures a b
  | rightFinisher =>
    simpa [FinisherBadSets.event, FinisherBadSets.count] using rightFinisherFailures a b

/-- Sum a decision census over the intermediate states, using only the
multiplicity at the cut and a separate rectangle count for each state. -/
theorem census_at_cut {R K : Type*} [Fintype R] [Fintype K] [DecidableEq K]
    (cut : R → K) (transport : R → Equiv.Perm (A × B × C))
    (a b : K → FinisherBadSets A B C) (d : K → CensusDecision) :
    (univ.filter (fun p : R × (A × B × C) =>
      (a (cut p.1)).event (b (cut p.1)) (d (cut p.1)) (transport p.1 p.2))).card =
    ∑ k : K, (univ.filter (fun r => cut r = k)).card * (a k).count (b k) (d k) := by
  rw [card_filter, Fintype.sum_prod_type]
  have h := sum_cut_fibers cut transport
    (fun (k : K) (p : A × B × C) => if (a k).event (b k) (d k) p then (1 : Nat) else 0)
  simpa only [← card_filter, FinisherBadSets.count_eq, nsmul_eq_mul, Nat.cast_id] using h

/-- Count the preimages of a piecewise permutation by testing one candidate
preimage for each branch. For the two binary prefix decisions there are
only four branches. -/
theorem piecewisePerm_fiber_card {R I : Type*} [Fintype R] [Fintype I]
    [DecidableEq R] [DecidableEq I] (branch : R → I) (route : I → Equiv.Perm R) (y : R) :
    (univ.filter (fun x => route (branch x) x = y)).card =
      (univ.filter (fun i => branch ((route i).symm y) = i)).card := by
  let a := {x : R // route (branch x) x = y}
  let b := {i : I // branch ((route i).symm y) = i}
  let f : a ≃ b :=
    { toFun := fun x => ⟨branch x.val, by
        have h := congrArg (route (branch x.val)).symm x.property
        rw [Equiv.symm_apply_apply] at h
        rw [← h]⟩
      invFun := fun i => ⟨(route i.val).symm y, by
        rw [i.property, Equiv.apply_symm_apply]⟩
      left_inv := fun x => Subtype.ext (by simp [← x.property])
      right_inv := fun i => Subtype.ext i.property }
  simpa only [a, b, Fintype.card_subtype] using Fintype.card_congr f

abbrev StandardBadSets := FinisherBadSets (Fin 70) (Fin 70) (Fin 70)

@[expose] def StandardBadSets.sixEach (a : StandardBadSets) : Prop :=
  a.first.card = 6 ∧ a.left.card = 6 ∧ a.right.card = 6

theorem secondWinners_card (a b : StandardBadSets)
    (ha : a.sixEach) (hb : b.sixEach) :
    (secondWinners a b).card =
      64 ^ 3 - (58 + (a.first ∩ b.first).card) *
        (58 + (a.left ∩ b.left).card) * (58 + (a.right ∩ b.right).card) := by
  obtain ⟨h₁, h₂, h₃⟩ := ha
  obtain ⟨h₄, h₅, h₆⟩ := hb
  simpa only [secondWinners, FinisherBadSets.good, inter_comm b.first a.first,
    inter_comm b.left a.left, inter_comm b.right a.right, Nat.mul_assoc] using
    second_choice_card a.first b.first a.left b.left a.right b.right h₁ h₄ h₂ h₅ h₃ h₆

theorem firstFinisher_count (a b : StandardBadSets)
    (ha : a.sixEach) (hb : b.sixEach) :
    a.count b .firstFinisher = 29400 - (6 - (a.first ∩ b.first).card) * 4096 :=
  fallback_first_finisher_card a.first b.first b.left b.right ha.1 hb.2.1 hb.2.2

theorem leftFinisher_count (a b : StandardBadSets)
    (ha : a.sixEach) (hb : b.sixEach) :
    a.count b .leftFinisher = 29400 - (6 - (a.left ∩ b.left).card) * 4096 := by
  change ((univ ×ˢ (a.left ×ˢ univ)) \ (b.firstᶜ ×ˢ (b.leftᶜ ×ˢ b.rightᶜ))).card = _
  have hab : a.left ∩ b.leftᶜ = a.left \ b.left := by ext x; simp
  rw [rectangle_sdiff_card, hab, card_sdiff, inter_comm b.left a.left]
  simp [ha.2.1, hb.1, hb.2.2, card_compl]
  congr 1
  ring

theorem rightFinisher_count (a b : StandardBadSets)
    (ha : a.sixEach) (hb : b.sixEach) :
    a.count b .rightFinisher = 29400 - (6 - (a.right ∩ b.right).card) * 4096 := by
  change ((univ ×ˢ (univ ×ˢ a.right)) \ (b.firstᶜ ×ˢ (b.leftᶜ ×ˢ b.rightᶜ))).card = _
  have hab : a.right ∩ b.rightᶜ = a.right \ b.right := by ext x; simp
  rw [rectangle_sdiff_card, hab, card_sdiff, inter_comm b.right a.right]
  simp [ha.2.2, hb.1, hb.2.1, card_compl]
  congr 1
  ring

/-- A bad palette and its complement represent the same bipartition. When
each family contains one representative per complementary pair, its overlap
with the other family is twice the number of matching bipartitions. -/
theorem pairedPalette_overlap {X : Type*} [DecidableEq X] (flip : Equiv.Perm X)
    (involution : Function.Involutive flip) (a b : Finset X)
    (ha : Disjoint a (a.map flip.toEmbedding)) :
    (((a ∪ a.map flip.toEmbedding) ∩ (b ∪ b.map flip.toEmbedding)).card) =
      2 * (a.filter fun x => x ∈ b ∨ flip x ∈ b).card := by
  let matched := a.filter fun x => x ∈ b ∨ flip x ∈ b
  have mem_flip (t : Finset X) (x : X) : x ∈ t.map flip.toEmbedding ↔ flip x ∈ t := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, hf⟩
      change flip y = x at hf
      rwa [← hf, involution]
    · intro hx
      exact ⟨flip x, hx, involution x⟩
  have hmerge : (a ∪ a.map flip.toEmbedding) ∩ (b ∪ b.map flip.toEmbedding) =
      matched ∪ matched.map flip.toEmbedding := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, mem_flip, matched, Finset.mem_filter]
    rw [involution x]
    tauto
  have hs : matched ⊆ a := Finset.filter_subset _ _
  rw [hmerge, Finset.card_union_of_disjoint (ha.mono hs (Finset.map_subset_map.mpr hs)),
    Finset.card_map, two_mul]

private theorem overlap_product_lower (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    58 ^ 3 + 3364 * (a + b + c) ≤ (58 + a) * (58 + b) * (58 + c) := by
  nlinarith only [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc,
    mul_nonneg (mul_nonneg ha hb) hc]

private theorem overlap_product_upper (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hua : a ≤ 6) (hub : b ≤ 6) (huc : c ≤ 6) :
    (58 + a) * (58 + b) * (58 + c) ≤ 58 ^ 3 + 3724 * (a + b + c) := by
  have pair (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hux : x ≤ 6) (huy : y ≤ 6) :
      x * y ≤ 3 * (x + y) := by
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr huy), mul_nonneg hy (sub_nonneg.mpr hux)]
  have triple (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
      (huy : y ≤ 6) (huz : z ≤ 6) : x * y * z ≤ 36 * x := by
    calc
      x * y * z ≤ x * 6 * 6 := by gcongr
      _ = 36 * x := by ring
  have h₁ := triple a b c ha hb hc hub huc
  have h₂ : a * b * c ≤ 36 * b := by simpa only [mul_comm a b] using triple b a c hb ha hc hua huc
  have h₃ : a * b * c ≤ 36 * c := by
    convert triple c a b hc ha hb hua hub using 1; ring
  nlinarith only [pair a b ha hb hua hub, pair a c ha hc hua huc, pair b c hb hc hub huc, h₁, h₂, h₃]

/-- Linear envelopes for the number of inputs switching to the second
finalist. The variables are the three overlaps of its six excluded palettes
with the first finalist's excluded palettes. -/
theorem secondChoice_envelope (a b c : Nat) (ha : a ≤ 6) (hb : b ≤ 6) (hc : c ≤ 6) :
    67032 - 3724 * (a + b + c) ≤ 64 ^ 3 - (58 + a) * (58 + b) * (58 + c) ∧
      64 ^ 3 - (58 + a) * (58 + b) * (58 + c) ≤ 67032 - 3364 * (a + b + c) := by
  have hlo : 58 ^ 3 + 3364 * (a + b + c) ≤ (58 + a) * (58 + b) * (58 + c) := by
    exact_mod_cast overlap_product_lower (a : ℝ) b c (by positivity) (by positivity) (by positivity)
  have hhi : (58 + a) * (58 + b) * (58 + c) ≤ 58 ^ 3 + 3724 * (a + b + c) := by
    exact_mod_cast overlap_product_upper (a : ℝ) b c (by positivity) (by positivity)
      (by positivity) (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc)
  have heq (v : Nat) : 64 ^ 3 - (58 ^ 3 + v) = 67032 - v := by omega
  exact ⟨heq _ ▸ Nat.sub_le_sub_left hhi _, heq _ ▸ Nat.sub_le_sub_left hlo _⟩


def overlapTotal (a b : StandardBadSets) : Nat :=
  (a.first ∩ b.first).card + (a.left ∩ b.left).card + (a.right ∩ b.right).card

/-- The linear upper estimate for a splitter decision. Only the sum of the
three overlap sizes is needed when the finalist bits differ. -/
def splitterCensusUpper (first second : Bool) (overlap : Nat) : Nat :=
  match first, second with
  | false, false => 0
  | false, true => 67032 - 3364 * overlap
  | true, false => 343000 - (67032 - 3724 * overlap)
  | true, true => 343000

theorem splitterCensus_le_upper (a b : StandardBadSets)
    (ha : a.sixEach) (hb : b.sixEach) (first second : Bool) :
    splitterCensus a b first second ≤ splitterCensusUpper first second (overlapTotal a b) := by
  have h (x y : Finset (Fin 70)) (hx : x.card = 6) : (x ∩ y).card ≤ 6 :=
    (card_le_card inter_subset_left).trans_eq hx
  have hbnd := secondChoice_envelope _ _ _ (h a.first b.first ha.1)
    (h a.left b.left ha.2.1) (h a.right b.right ha.2.2)
  rw [← secondWinners_card a b ha hb] at hbnd
  have hs : (secondWinners a b).card ≤ 343000 := by
    have hu := card_le_card (subset_univ (secondWinners a b))
    simpa only [card_univ, Fintype.card_prod, Fintype.card_fin] using hu
  cases first <;> cases second <;>
    simp only [splitterCensus, splitterCensusUpper, overlapTotal, Fintype.card_prod,
      Fintype.card_fin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
  · exact Nat.le_refl _
  · exact hbnd.2
  · exact Nat.sub_le_sub_left hbnd.1 _
  · exact le_of_eq (Nat.sub_add_cancel hs)

/-- A numerical bound for one census summand, expressed entirely in terms
of the seven splitter-stage bits or the three finisher overlaps. -/
def rectangleCountUpper (a b : StandardBadSets) : CensusDecision → Nat
  | .splitter x y => splitterCensusUpper x y (overlapTotal a b)
  | .firstFinisher => 29400 - (6 - (a.first ∩ b.first).card) * 4096
  | .leftFinisher => 29400 - (6 - (a.left ∩ b.left).card) * 4096
  | .rightFinisher => 29400 - (6 - (a.right ∩ b.right).card) * 4096

theorem rectangleCount_le_upper (a b : StandardBadSets) (ha : a.sixEach) (hb : b.sixEach)
    (d : CensusDecision) : a.count b d ≤ rectangleCountUpper a b d := by
  cases d with
  | splitter x y => exact splitterCensus_le_upper a b ha hb x y
  | firstFinisher => exact le_of_eq (firstFinisher_count a b ha hb)
  | leftFinisher => exact le_of_eq (leftFinisher_count a b ha hb)
  | rightFinisher => exact le_of_eq (rightFinisher_count a b ha hb)

/-- A splitter count bound using just the first finisher overlap. The tail
overlaps are bounded using their full possible range, zero to six each. -/
def splitterFirstOverlapUpper (first second : Bool) (overlap : Nat) : Nat :=
  match first, second with
  | false, false => 0
  | false, true => 64 ^ 3 - (58 + overlap) * 58 * 58
  | true, false => 343000 - (64 ^ 3 - (58 + overlap) * 64 * 64)
  | true, true => 343000

theorem splitterCensus_le_firstOverlap (a b : StandardBadSets) (ha : a.sixEach) (hb : b.sixEach)
    (first second : Bool) :
    splitterCensus a b first second ≤ splitterFirstOverlapUpper first second (a.first ∩ b.first).card := by
  let x := (a.first ∩ b.first).card
  let y := (a.left ∩ b.left).card
  let z := (a.right ∩ b.right).card
  have hy : y ≤ 6 := (card_le_card inter_subset_left).trans_eq ha.2.1
  have hz : z ≤ 6 := (card_le_card inter_subset_left).trans_eq ha.2.2
  have hs : (secondWinners a b).card ≤ 343000 := by
    have h := card_le_card (subset_univ (secondWinners a b))
    simpa only [card_univ, Fintype.card_prod, Fintype.card_fin] using h
  have hlo : 64 ^ 3 - (58 + x) * 64 * 64 ≤ (secondWinners a b).card := by
    rw [secondWinners_card a b ha hb]
    apply Nat.sub_le_sub_left
    change (58 + x) * (58 + y) * (58 + z) ≤ _
    gcongr <;> omega
  have hhi : (secondWinners a b).card ≤ 64 ^ 3 - (58 + x) * 58 * 58 := by
    rw [secondWinners_card a b ha hb]
    apply Nat.sub_le_sub_left
    change _ ≤ (58 + x) * (58 + y) * (58 + z)
    gcongr <;> omega
  cases first <;> cases second <;>
    simp only [splitterCensus, splitterFirstOverlapUpper, Fintype.card_prod, Fintype.card_fin,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
  · exact Nat.le_refl _
  · exact hhi
  · exact Nat.sub_le_sub_left hlo _
  · exact le_of_eq (Nat.sub_add_cancel hs)

/-- For splitter stages the bound needs only the first overlap. Finisher
stages use the exact count from their own overlap. -/
def marginalRectangleCount (a b : StandardBadSets) (d : CensusDecision) : Nat :=
  match d with
  | .splitter x y => splitterFirstOverlapUpper x y (a.first ∩ b.first).card
  | .firstFinisher => rectangleCountUpper a b d
  | .leftFinisher => rectangleCountUpper a b d
  | .rightFinisher => rectangleCountUpper a b d

theorem rectangleCount_le_marginal (a b : StandardBadSets) (ha : a.sixEach) (hb : b.sixEach)
    (d : CensusDecision) : a.count b d ≤ marginalRectangleCount a b d := by
  cases d with
  | splitter x y => exact splitterCensus_le_firstOverlap a b ha hb x y
  | firstFinisher => exact rectangleCount_le_upper a b ha hb _
  | leftFinisher => exact rectangleCount_le_upper a b ha hb _
  | rightFinisher => exact rectangleCount_le_upper a b ha hb _

/-- Sum the first-overlap bound from the first finalist's rare count, the two
counts of changed bits, and the first overlap totals on those two subsets. -/
theorem sum_splitterFirstOverlapUpper {X : Type*} (domain : Finset X)
    (first second : X → Bool) (overlap : X → Nat)
    (h : ∀ x ∈ domain, overlap x ≤ 6) :
    let rare := domain.filter fun x => first x
    let loss := domain.filter fun x => first x && !second x
    let gain := domain.filter fun x => !first x && second x
    (∑ x ∈ domain, splitterFirstOverlapUpper (first x) (second x) (overlap x)) +
      24576 * loss.card + 3364 * (∑ x ∈ gain, overlap x) =
      343000 * rare.card + 4096 * (∑ x ∈ loss, overlap x) + 67032 * gain.card := by
  dsimp only
  simp only [card_filter, sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have he := h x hx
  cases ha : first x <;> cases hb : second x <;>
    simp [splitterFirstOverlapUpper] <;> omega

open Network PackedChoose TwoOptionNetwork

@[expose] def firstGoodTailMark (i : Fin 2) : Bool := i == 1
@[expose] def firstGoodTailTargetCode (i : Fin 16) : Fin 2 := if i.val < 8 then 1 else 0

@[expose] def firstGoodTailInitial : Nat :=
  encodePlanes coarseSecondSize (n := 16) fun i => plane 16 8 i.val

/-- Replay all 12,870 coarse tail choices in one packed binary simulation. -/
@[expose] def firstGoodTailCheck (acts : List Nat) : Bool :=
  packetCheck refinedSplit16 coarseSecondSize [firstGoodTailMark] (fun _ => firstGoodTailInitial) firstGoodTailTargetCode acts

theorem firstGoodTailCheck_sound {acts : List Nat} (h : firstGoodTailCheck acts = true)
    (lane : Fin coarseSecondSize) :
    eval bitSwap (chosenSwaps refinedSplit16 (laneWord acts lane.val))
      (unrankBits 16 8 lane.val) = 255#16 := by
  have hr (i : Fin 16) : readLane coarseSecondSize lane.val firstGoodTailInitial i =
      (unrankBits 16 8 lane.val).getLsbD i.val := by
    unfold firstGoodTailInitial
    rw [readLane_encodePlanes lane.isLt]
    let j := lane.cast coarseSecondSize_eq
    have hj := testBit_plane_unrank j i.val
    have hu := unrankBits_spec j
    exact hj.trans (congrArg (fun x : BitVec 16 => x.getLsbD i.val) hu).symm
  have he := packetCheck_sound h lane firstGoodTailMark (by simp)
  change eval colorSwap (chosenSwaps refinedSplit16 (laneWord acts lane.val))
    (readLane coarseSecondSize lane.val firstGoodTailInitial) = firstGoodTailMark ∘ firstGoodTailTargetCode at he
  have hu : pack (readLane coarseSecondSize lane.val firstGoodTailInitial) =
      unrankBits 16 8 lane.val := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact (getLsbD_pack _ ⟨i, hi⟩).trans (hr ⟨i, hi⟩)
  let swaps := chosenSwaps refinedSplit16 (laneWord acts lane.val)
  have hp : pack (eval colorSwap swaps (readLane coarseSecondSize lane.val firstGoodTailInitial)) =
      eval bitSwap swaps (pack (readLane coarseSecondSize lane.val firstGoodTailInitial)) :=
    packing_commutes id swaps (readLane coarseSecondSize lane.val firstGoodTailInitial)
  change eval bitSwap swaps (unrankBits 16 8 lane.val) = _
  rw [← hu, ← hp, he]
  decide

def firstGoodTailRoute {acts : List Nat} (h : firstGoodTailCheck acts = true)
    (lane : Fin coarseSecondSize) :
    Route refinedSplit16 (unrankBits 16 8 lane.val) 255#16 :=
  ⟨laneWord acts lane.val,
    (List.length_map _).trans (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1),
    firstGoodTailCheck_sound h lane⟩

theorem splitterCensus_same_finalist (a : StandardBadSets) (bit : Bool) :
    splitterCensus a a bit bit = if bit then 343000 else 0 := by
  have h (x : StandardBadSets) : secondWinners x x = ∅ := by simp [secondWinners]
  cases bit <;> simp [splitterCensus, h]

theorem repeatedFinalist_first (a : StandardBadSets) (h : a.sixEach) :
    a.count a .firstFinisher = 29400 := by
  rw [firstFinisher_count a a h h, inter_self, h.1]

theorem repeatedFinalist_left (a : StandardBadSets) (h : a.sixEach) :
    a.count a .leftFinisher = 29400 := by
  rw [leftFinisher_count a a h h, inter_self, h.2.1]

theorem repeatedFinalist_right (a : StandardBadSets) (h : a.sixEach) :
    a.count a .rightFinisher = 29400 := by
  rw [rightFinisher_count a a h h, inter_self, h.2.2]

/-- For a single proposal per cut state the same tail histogram serves all
states. The first route acts on the tail masks by a permutation. -/
theorem sum_repeatedFinalist_tail {X Y : Type*} [Fintype Y]
    (states : Finset X) (transport : X → Equiv.Perm Y) (bit : Y → Bool)
    (bad : X → Y → StandardBadSets) :
    (∑ x ∈ states, ∑ y : Y, splitterCensus (bad x y) (bad x y)
      (bit (transport x y)) (bit (transport x y))) =
    states.card * (343000 * (univ.filter fun y => bit y).card) := by
  simp only [splitterCensus_same_finalist]
  have h (x : X) :
      (∑ y : Y, if bit (transport x y) then 343000 else 0) =
      343000 * (univ.filter fun y => bit y).card := by
    rw [card_filter, mul_sum]
    exact Fintype.sum_equiv (transport x) _ _
      (fun y => by cases bit (transport x y) <;> simp)
  simp [h]

end Rubik.Cube.Slotnet61.Lookahead
