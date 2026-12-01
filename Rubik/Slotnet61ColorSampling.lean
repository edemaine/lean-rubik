module

public import Rubik.Slotnet61Routing
public import Rubik.SlotnetOddRowReference
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic

/-! Even wire permutations suffice to sample a balanced coloring uniformly.
The duplicate colors let us change the parity of a reordering. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Equiv Network

abbrev BalancedColoring := {q : Fin 24 → Color // Reorders orbitTarget q}

noncomputable instance : Fintype BalancedColoring := Fintype.ofFinite _

abbrev EvenWires := alternatingGroup (Fin 24)

/-- Precomposition by an even wire permutation preserves balance. -/
def recolor (q : BalancedColoring) (p : EvenWires) : BalancedColoring :=
  ⟨q.val ∘ p.val, q.property.trans ⟨p.val, rfl⟩⟩

private theorem target_even_reorders (q : BalancedColoring) :
    ∃ p : EvenWires, q.val = orbitTarget ∘ p.val := by
  obtain ⟨p, hp⟩ := q.property
  by_cases hsign : p.sign = 1
  · exact ⟨⟨p, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩, hp⟩
  have hneg : p.sign = -1 := by
    rcases Int.isUnit_eq_one_or (Units.isUnit p.sign) with h | h
    · exact (hsign (Units.ext h)).elim
    · exact Units.ext h
  let s := Equiv.swap (0 : Fin 24) 1
  have hs : s.sign = -1 := Equiv.Perm.sign_swap (by decide)
  have hperm : s * p ∈ alternatingGroup (Fin 24) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, hs, hneg, neg_mul_neg, one_mul]
  refine ⟨⟨s * p, hperm⟩, ?_⟩
  have hsame : ∀ i : Fin 24, orbitTarget (s i) = orbitTarget i := by decide
  funext i
  rw [hp]
  exact (hsame (p i)).symm

theorem exists_even_recolor (q r : BalancedColoring) :
    ∃ p : EvenWires, recolor q p = r := by
  obtain ⟨a, ha⟩ := target_even_reorders q
  obtain ⟨b, hb⟩ := target_even_reorders r
  refine ⟨a⁻¹ * b, Subtype.ext ?_⟩
  funext i
  change q.val (a.val.symm (b.val i)) = r.val i
  rw [ha, hb]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]

theorem recolor_mul (q : BalancedColoring) (p r : EvenWires) :
    recolor q (p * r) = recolor (recolor q p) r := rfl

private theorem fiber_card_eq (q r s : BalancedColoring) :
    Nat.card {p : EvenWires // recolor q p = r} =
      Nat.card {p : EvenWires // recolor q p = s} := by
  obtain ⟨h, hh⟩ := exists_even_recolor r s
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.mulRight h) ?_
  intro p
  change recolor q p = r ↔ recolor q (p * h) = s
  rw [recolor_mul, ← hh]
  constructor
  · intro he
    rw [he]
  · intro he
    have hundo (c : BalancedColoring) : recolor (recolor c h) h⁻¹ = c := by
      rw [← recolor_mul, mul_inv_cancel]
      rfl
    simpa only [hundo] using congrArg (fun c => recolor c h⁻¹) he

theorem filter_card_of_equal_fibers {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (reference : B) (test : B → Bool)
    (he : ∀ b, Nat.card {a : A // f a = b} = Nat.card {a : A // f a = reference}) :
    (Finset.univ.filter fun a : A => test (f a)).card * Fintype.card B =
      (Finset.univ.filter fun b : B => test b).card * Fintype.card A := by
  classical
  let k := Nat.card {a : A // f a = reference}
  have hfiber (b : B) : (Finset.univ.filter fun a : A => f a = b).card = k := by
    have h := he b
    let _ : Fintype {a : A // f a = b} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact h
  let target := Finset.univ.filter (fun b : B => test b)
  have htarget : (Finset.univ.filter fun a : A => test (f a)).card =
      target.card * k := by
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset A) target f
    simpa [target, hfiber] using h.symm
  have htotal : Fintype.card A = Fintype.card B * k := by
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset A) (Finset.univ : Finset B) f
    simpa [hfiber] using h.symm
  rw [htarget, htotal]
  change (target.card * k) * Fintype.card B = target.card * (Fintype.card B * k)
  ac_rfl

/-- A change of coordinates in a finite sample space preserves event counts. -/
theorem filter_card_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (test : B → Bool) :
    (Finset.univ.filter fun a : A => test (e a)).card =
      (Finset.univ.filter fun b : B => test b).card := by
  let _ : Fintype {a : A // test (e a) = true} := Fintype.ofFinite _
  let _ : Fintype {b : B // test b = true} := Fintype.ofFinite _
  have h := Fintype.card_congr
    (Equiv.subtypeEquiv (p := fun a => test (e a) = true) (q := fun b => test b = true)
      e (fun _ => Iff.rfl))
  simpa only [Fintype.card_subtype] using h

/-- Sampling all even permutations gives equal multiplicity to every
balanced coloring, regardless of the starting coloring. -/
theorem recolor_filter_card (q : BalancedColoring) (test : BalancedColoring → Bool) :
    (Finset.univ.filter fun p : EvenWires => test (recolor q p)).card *
      Fintype.card BalancedColoring =
    (Finset.univ.filter (fun q : BalancedColoring => test q)).card * Fintype.card EvenWires :=
  filter_card_of_equal_fibers (recolor q) q test (fun r => fiber_card_eq q r q)

noncomputable section

/-- The reference sampling word works on odd cubes with its axial correction. -/
def oddSampleWord (p : EvenWires) : List (Odd.Move 1) :=
  Classical.choose
    (SlotnetRowRandomization.exists_paired_row_word p.val p.property)

/-- The ordinary turns of that word give the same sampling family on even cubes. -/
def sampleWord (p : EvenWires) : List (Move 2) :=
  SlotnetRowRandomization.ordinaryWord (oddSampleWord p)

theorem sampleWord_realizes (p : EvenWires) :
    SlotnetRowRandomization.Realizes SlotnetRowRandomization.exceptional p.val (sampleWord p) :=
  (Classical.choose_spec
    (SlotnetRowRandomization.exists_paired_row_word p.val p.property)).1

theorem oddSampleWord_local (p : EvenWires) (tag : Option (Fin 2)) :
    eval (Odd.localAction tag) (oddSampleWord p) = 1 :=
  (Classical.choose_spec
    (SlotnetRowRandomization.exists_paired_row_word p.val p.property)).2 tag

def sampleWordBound : ℕ := (Finset.univ : Finset EvenWires).sup fun p => (sampleWord p).length

theorem sampleWord_length_le (p : EvenWires) : (sampleWord p).length ≤ sampleWordBound :=
  Finset.le_sup (f := fun r : EvenWires => (sampleWord r).length) (Finset.mem_univ p)

end

end Rubik.Cube.Slotnet61
