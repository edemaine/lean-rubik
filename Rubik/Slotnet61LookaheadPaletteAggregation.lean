module

public import Rubik.Slotnet61LookaheadPaletteColumnCounts
public import Rubik.Slotnet61LookaheadEligibilityMass
public import Rubik.PackedRuns
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Interpret a sorted occurrence table as a finite multiset and transport
its weights from the original cut. These lemmas do not use any choice of
sorting network or any numerical moment values. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network PackedDigits Finset

/-- Multiplicity is invariant when all columns are permuted together. -/
theorem card_key_permuted {width : Nat} {K : Type*}
    (key : Fin width → K) (reorder : Equiv.Perm (Fin width)) (k : K) :
    Nat.card {i : Fin width // key (reorder i) = k} =
      Nat.card {i : Fin width // key i = k} :=
  Nat.card_congr (Equiv.subtypeEquiv reorder fun _ => Iff.rfl)

private theorem card_list_occurrences {A : Type*} [DecidableEq A] (xs : List A) (x : A) :
    Nat.card {i : Fin xs.length // xs[i] = x} = xs.count x := by
  let hits := (univ : Finset (Fin xs.length)).filter fun i => xs[i] = x
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype hits (fun i => by simp [hits]), card_filter]
  have rows : (List.finRange xs.length).map xs.get = xs := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  conv_rhs =>
    rw [← rows, List.count_eq_countP, List.countP_map]
  have same (i : Fin xs.length) : (if xs[i] = x then 1 else 0) =
      if xs.get i == x then 1 else 0 := by simp [beq_iff_eq]
  simp only [same, ← List.sum_ofFn, List.ofFn_eq_map]
  have count (indices : List (Fin xs.length)) :
      (indices.map fun i => if xs.get i == x then 1 else 0).sum =
        indices.countP (fun i => xs.get i == x) := by
    induction indices with
    | nil => rfl
    | cons i rest ih =>
      rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
      cases bit : xs.get i == x <;> simp [bit, Nat.add_comm]
  exact count _

/-- The occurrences certified by the column recurrence have the original
bad-route multiplicity, including after a reordering of rows. -/
theorem paletteOccurrences_card (stages : List (SwapOptions 24)) (x : PaletteState)
    (reorder : Equiv.Perm (Fin (paletteOccurrences stages).length)) :
    Nat.card {i : Fin (paletteOccurrences stages).length // (paletteOccurrences stages)[reorder i] = x} =
      continuationCount firstPaletteTerminal (stages.map paletteStep) x := by
  rw [← paletteOccurrences_count]
  exact (card_key_permuted (fun i => (paletteOccurrences stages)[i]) reorder x).trans
    (card_list_occurrences _ _)

/-- Grouping original first masks by their fixed-prefix image multiplies
the contribution at a cut by the certified prefix-fiber weight. -/
theorem sum_cutWeight (f : BitVec 24 → Nat) :
    (∑ cut : Fin (2 ^ 24),
      planeCount cut.val cutWeightPlanes * f (BitVec.ofFin cut)) =
      ∑ input : Fin (2 ^ 24),
        let x := BitVec.ofFin input
        if x.cpop.toNat = 8 then f (firstGoodAfterPrefix x) else 0 := by
  have count (cut : Fin (2 ^ 24)) := cutWeightPlanes_sound (BitVec.ofFin cut)
  simp only [BitVec.toNat_ofFin] at count
  simp_rw [count, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro input _
  by_cases h : (BitVec.ofFin input).cpop.toNat = 8
  · simp only [h, true_and, ↓reduceIte]
    let cut := (firstGoodAfterPrefix (BitVec.ofFin input)).toFin
    have eq (c : Fin (2 ^ 24)) :
        firstGoodAfterPrefix (BitVec.ofFin input) = BitVec.ofFin c ↔ c = cut := by
      exact ⟨fun h => (congrArg BitVec.toFin h).symm, fun h => BitVec.eq_of_toNat_eq (congrArg Fin.val h.symm)⟩
    simp only [eq, sum_ite_eq', mem_univ, ite_true]
    rfl
  · simp [h]

end Rubik.Cube.Slotnet61.Lookahead
