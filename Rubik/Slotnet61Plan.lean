module

public import Rubik.Slotnet61SparseChoices
import Mathlib.Tactic

/-! Assemble a choice word whose measured bits come
from the two binary masks. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Network TwoOptionNetwork

def evalOptions {S : Type*} (stages : List (Bool → Equiv.Perm S)) (bits : List Bool) :
    Equiv.Perm S :=
  eval id (stages.zipWith (fun t b => t b) bits)

private theorem exists_evalOptions {S : Type*} (stages : List (Bool → Equiv.Perm S))
    (q r : S) (h : Routes stages q r) :
    ∃ choices : List Bool, choices.length = stages.length ∧ evalOptions stages choices q = r := by
  induction stages generalizing q with
  | nil => exact ⟨[], rfl, h⟩
  | cons t ts ih =>
    obtain ⟨b, hb⟩ := h
    obtain ⟨choices, hlen, hc⟩ := ih _ hb
    refine ⟨b :: choices, by simp [hlen], ?_⟩
    simpa only [evalOptions, List.zipWith_cons_cons, eval_cons, Equiv.Perm.mul_apply, id_eq] using hc

private theorem evalOptions_append {S : Type*} (a b : List (Bool → Equiv.Perm S))
    (x y : List Bool) (h : x.length = a.length) :
    evalOptions (a ++ b) (x ++ y) = evalOptions b y * evalOptions a x := by
  unfold evalOptions
  rw [List.zipWith_append h.symm, eval_append]

private theorem evalOptions_colorStages {n : ℕ} (stages : List (SwapOptions n))
    (choices : List Bool) :
    evalOptions (colorStages stages) choices = eval colorSwap (chosenSwaps stages choices) := by
  induction stages generalizing choices with
  | nil => rfl
  | cons t ts ih =>
    cases choices with
    | nil => rfl
    | cons b bs =>
      have hrec := ih bs
      simp only [evalOptions, colorStages, chosenSwaps, List.map_cons, List.zipWith_cons_cons,
        List.flatten_cons, eval_cons, eval_append, id_eq] at hrec ⊢
      rw [hrec]

private theorem evalOptions_left {n m : ℕ} (stages : List (Bool → Equiv.Perm (Fin n → Color)))
    (bits : List Bool) (q : Fin n → Color) (r : Fin m → Color) :
    evalOptions (stages.map fun s b => onLeft (m := m) (s b)) bits ((groups n m Color).symm (q, r)) =
      (groups n m Color).symm (evalOptions stages bits q, r) := by
  induction stages generalizing bits q with
  | nil => rfl
  | cons s stages ih =>
    cases bits with
    | nil => rfl
    | cons b bits =>
      simp only [evalOptions, List.map_cons, List.zipWith_cons_cons, eval_cons, Equiv.Perm.mul_apply,
        id_eq]
      have hs : onLeft (m := m) (s b) ((groups n m Color).symm (q, r)) =
          (groups n m Color).symm (s b q, r) := by simp [onLeft]
      rw [hs]
      exact ih bits (s b q)

private theorem evalOptions_right {n m : ℕ} (stages : List (Bool → Equiv.Perm (Fin m → Color)))
    (bits : List Bool) (q : Fin n → Color) (r : Fin m → Color) :
    evalOptions (stages.map fun s b => onRight (n := n) (s b)) bits ((groups n m Color).symm (q, r)) =
      (groups n m Color).symm (q, evalOptions stages bits r) := by
  induction stages generalizing bits r with
  | nil => rfl
  | cons s stages ih =>
    cases bits with
    | nil => rfl
    | cons b bits =>
      simp only [evalOptions, List.map_cons, List.zipWith_cons_cons, eval_cons, Equiv.Perm.mul_apply,
        id_eq]
      have hs : onRight (n := n) (s b) ((groups n m Color).symm (q, r)) =
          (groups n m Color).symm (q, s b r) := by simp [onRight]
      rw [hs]
      exact ih bits (s b r)

noncomputable section

private def afterSecondSplit (q : BalancedColoring) : Fin 16 → Color :=
  eval colorSwap (chosenSwaps split16 (split16ChoiceWord (secondInput q))) (rightColoring q)

private theorem second_split_reorders (q : BalancedColoring) :
    Reorders (pairTarget 2 3) (afterSecondSplit q ∘ Fin.castAdd 8) ∧
      Reorders (pairTarget 4 5) (afterSecondSplit q ∘ Fin.natAdd 8) := by
  let swaps := chosenSwaps split16 (split16ChoiceWord (secondInput q))
  have hs : Reorders tailTarget (afterSecondSplit q) :=
    (rightColoring_reorders q).trans ⟨_, colorSwap_word swaps _⟩
  have hp : pack (secondFlag ∘ afterSecondSplit q) = 255#16 := by
    change pack (secondFlag ∘ eval colorSwap swaps (rightColoring q)) = _
    rw [packing_commutes]
    exact split16ChoiceWord_routes (secondInput q)
  have htarget : pack (secondFlag ∘ tailTarget) = 255#16 := by decide
  have hf : secondFlag ∘ afterSecondSplit q = secondFlag ∘ tailTarget := by
    funext i
    simpa only [getLsbD_pack] using
      congrArg (fun x : BitVec 16 => x.getLsbD i.val) (hp.trans htarget.symm)
  have hl (i : Fin 8) : secondFlag (pairTarget 2 3 i) = true := by fin_cases i <;> decide
  have hr (i : Fin 8) : secondFlag (pairTarget 4 5 i) = false := by fin_cases i <;> decide
  exact hs.restrict secondFlag hl hr hf

/-- The full route uses the checked rare bits at the sparse stages. -/
theorem exists_plan (q : BalancedColoring) : ∃ bits : List Bool,
    bits.length = 61 ∧ evalOptions stages bits q.val = orbitTarget ∧
    ∀ i ∈ sparseStageList, bits[i.val]? = some (rareBit i q) := by
  let p24 := split24ChoiceWord (firstInput q)
  let p16 := split16ChoiceWord (secondInput q)
  let x := colorStages (finish 0)
  let y := colorStages (finish 1)
  let z := colorStages (finish 2)
  obtain ⟨a, ha, hA⟩ := exists_evalOptions x (leftColoring q) (pairTarget 0 1)
    (finish_routes 0 0 1 (by decide) _ (splitColoring_reorders q).1)
  obtain ⟨b, hb, hB⟩ := exists_evalOptions y (afterSecondSplit q ∘ Fin.castAdd 8)
    (pairTarget 2 3) (finish_routes 1 2 3 (by decide) _ (second_split_reorders q).1)
  obtain ⟨c, hc, hC⟩ := exists_evalOptions z (afterSecondSplit q ∘ Fin.natAdd 8)
    (pairTarget 4 5) (finish_routes 2 4 5 (by decide) _ (second_split_reorders q).2)
  have h24 := split24ChoiceWord_length (firstInput q)
  have h16 := split16ChoiceWord_length (secondInput q)
  change p24.length = split24.length at h24
  change p16.length = split16.length at h16
  have hp24 : p24.length = (colorStages split24).length := by simpa [colorStages] using h24
  have hp16 : p16.length = (colorStages split16).length := by simpa [colorStages] using h16
  have hpa : (p24 ++ a).length =
      (colorStages split24 ++ (x.map fun t b => onLeft (m := 16) (t b))).length := by
    simp only [List.length_append, List.length_map, hp24, ha]
  have hpb : (p16 ++ b).length =
      (colorStages split16 ++ (y.map fun t b => onLeft (m := 8) (t b))).length := by
    simp only [List.length_append, List.length_map, hp16, hb]
  have hfirst : evalOptions (colorStages split24) p24 q.val = (splitColoring q).val := by
    rw [evalOptions_colorStages]
    rfl
  have hsecond : evalOptions (colorStages split16) p16 (rightColoring q) = afterSecondSplit q := by
    rw [evalOptions_colorStages]
    rfl
  have hA' : evalOptions x a ((groups 8 16 Color) (splitColoring q).val).1 =
      pairTarget 0 1 := hA
  have hB' : evalOptions y b ((groups 8 8 Color) (afterSecondSplit q)).1 = pairTarget 2 3 := hB
  have hC' : evalOptions z c ((groups 8 8 Color) (afterSecondSplit q)).2 = pairTarget 4 5 := hC
  have ht : evalOptions tail (p16 ++ b ++ c) (rightColoring q) = tailTarget := by
    change evalOptions (colorStages split16 ++
      (y.map fun t b => onLeft (m := 8) (t b)) ++ (z.map fun t b => onRight (n := 8) (t b)))
      (p16 ++ b ++ c) (rightColoring q) = _
    rw [evalOptions_append _ _ _ _ hpb, evalOptions_append _ _ _ _ hp16,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsecond,
      ← (groups 8 8 Color).symm_apply_apply (afterSecondSplit q)]
    exact (by
      rw [evalOptions_left, hB', evalOptions_right, hC']
      rfl)
  have ht' : evalOptions tail (p16 ++ b ++ c) ((groups 8 16 Color) (splitColoring q).val).2 =
      tailTarget := ht
  have hall : evalOptions stages (p24 ++ a ++ (p16 ++ b ++ c)) q.val = orbitTarget := by
    change evalOptions (colorStages split24 ++ (x.map fun t b => onLeft (m := 16) (t b)) ++
      (tail.map fun t b => onRight (n := 8) (t b))) (p24 ++ a ++ (p16 ++ b ++ c)) q.val = _
    rw [evalOptions_append _ _ _ _ hpa, evalOptions_append _ _ _ _ hp24,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hfirst,
      ← (groups 8 16 Color).symm_apply_apply (splitColoring q).val]
    exact (by
      rw [evalOptions_left, hA', evalOptions_right, ht']
      rfl)
  have hlenA : a.length = 7 := ha.trans (by decide)
  have hlenB : b.length = 7 := hb.trans (by decide)
  have hlenC : c.length = 7 := hc.trans (by decide)
  have hlen24 : p24.length = 24 := h24.trans (by decide)
  have hlen16 : p16.length = 16 := h16.trans (by decide)
  refine ⟨p24 ++ a ++ (p16 ++ b ++ c), ?_, hall, ?_⟩
  · simp only [List.length_append, hlen24, hlenA, hlen16, hlenB, hlenC]
  · intro i hi
    have h24bits := split24ChoiceWord_bits (firstInput q)
    have h16bits := split16ChoiceWord_bits (secondInput q)
    rcases (mem_sparseStageList i).mp hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change ((p24 ++ a) ++ (p16 ++ b ++ c))[0]? = _
      rw [List.getElem?_append_left (by simp [hlen24, hlenA]),
          List.getElem?_append_left (by simp [hlen24])]
      exact (split24ChoiceWord_prefix (firstInput q)).1
    · change ((p24 ++ a) ++ (p16 ++ b ++ c))[1]? = _
      rw [List.getElem?_append_left (by simp [hlen24, hlenA]),
          List.getElem?_append_left (by simp [hlen24])]
      exact (split24ChoiceWord_prefix (firstInput q)).2
    · change ((p24 ++ a) ++ (p16 ++ b ++ c))[2]? = _
      rw [List.getElem?_append_left (by simp [hlen24, hlenA]),
          List.getElem?_append_left (by simp [hlen24])]
      exact h24bits.1
    · change ((p24 ++ a) ++ (p16 ++ b ++ c))[3]? = _
      rw [List.getElem?_append_left (by simp [hlen24, hlenA]),
          List.getElem?_append_left (by simp [hlen24])]
      exact h24bits.2.1
    · change ((p24 ++ a) ++ (p16 ++ b ++ c))[4]? = _
      rw [List.getElem?_append_left (by simp [hlen24, hlenA]),
          List.getElem?_append_left (by simp [hlen24])]
      exact h24bits.2.2
    · change ((p24 ++ a) ++ (p16 ++ b ++ c))[31]? = _
      rw [List.getElem?_append_right (by simp [hlen24, hlenA])]
      simp only [List.length_append, hlen24, hlenA, Nat.reduceAdd, Nat.reduceSub]
      rw [List.getElem?_append_left (by simp [hlen16, hlenB]),
          List.getElem?_append_left (by simp [hlen16])]
      exact h16bits.1
    · change ((p24 ++ a) ++ (p16 ++ b ++ c))[32]? = _
      rw [List.getElem?_append_right (by simp [hlen24, hlenA])]
      simp only [List.length_append, hlen24, hlenA, Nat.reduceAdd, Nat.reduceSub]
      rw [List.getElem?_append_left (by simp [hlen16, hlenB]),
          List.getElem?_append_left (by simp [hlen16])]
      exact h16bits.2.1
    · change ((p24 ++ a) ++ (p16 ++ b ++ c))[33]? = _
      rw [List.getElem?_append_right (by simp [hlen24, hlenA])]
      simp only [List.length_append, hlen24, hlenA, Nat.reduceAdd, Nat.reduceSub]
      rw [List.getElem?_append_left (by simp [hlen16, hlenB]),
          List.getElem?_append_left (by simp [hlen16])]
      exact h16bits.2.2

end

end Rubik.Cube.Slotnet61
