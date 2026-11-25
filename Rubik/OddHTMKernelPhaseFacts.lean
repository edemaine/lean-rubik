module

public import Rubik.OddHTMWordCertificate
public import Rubik.OddHTMPhaseTwoModel
import Mathlib.Tactic

/-! Phase-one invariants certified from the offline move table. These
proofs do not need the native stabilizer-chain checks. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

theorem turnAt_surjective : Function.Surjective turnAt := by
  intro t
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (mem_turns t)
  exact ⟨⟨i, turnCount ▸ hi⟩, he⟩

private def checkPhase (t : Fin 18) : Bool :=
  if turnAt t ∈ phaseTwoMoves then
    (List.finRange 54).all fun i =>
      phaseLabel (stickerAt (moveImages t)[i.val]) == phaseLabel (stickerAt i)
  else true

private def checkArity (t : Fin 18) : Bool :=
  (List.finRange 54).all fun i =>
    pieceArity (stickerAt (moveImages t)[i.val]) == pieceArity (stickerAt i)

set_option maxRecDepth 8192 in
private theorem checkPhase_true (t : Fin 18) : checkPhase t = true := by
  fin_cases t <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem checkArity_true (t : Fin 18) : checkArity t = true := by
  fin_cases t <;> decide +kernel

theorem phaseTwo_preserves {t : Turn} (ht : t ∈ phaseTwoMoves) :
    action t ∈ phaseStabilizer := by
  obtain ⟨ti, rfl⟩ := turnAt_surjective t
  intro s
  obtain ⟨i, rfl⟩ := stickerAt_surjective s
  have h := checkPhase_true ti
  rw [checkPhase, ite_eq_left ht] at h
  rw [← move_matches ti i]
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))

theorem cubeGroup_le_arityStabilizer : cubeGroup ≤ arityStabilizer := by
  rw [cubeGroup, Subgroup.closure_le]
  intro a ha
  change a ∈ turns.map action at ha
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨ti, rfl⟩ := turnAt_surjective t
  intro s
  obtain ⟨i, rfl⟩ := stickerAt_surjective s
  rw [← move_matches ti i]
  exact beq_iff_eq.mp (List.all_eq_true.mp (checkArity_true ti) i (List.mem_finRange i))

theorem phaseTwo_le_preservedPhase : phaseTwoGroup ≤ preservedPhase := by
  rw [phaseTwoGroup, Subgroup.closure_le]
  intro a ha
  change a ∈ phaseTwoMoves.map action at ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact ⟨Subgroup.subset_closure (List.mem_map_of_mem (mem_turns t)), phaseTwo_preserves ht⟩

set_option maxRecDepth 8192 in
theorem referenceStickers_nodup : referenceStickers.Nodup := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem marked_sizes :
    (markedStickers 3 .y).length = 8 ∧ (markedStickers 2 .y).length = 8 ∧
      (markedStickers 2 .x).length = 4 := by
  decide +kernel

end Rubik.Cube.Odd.HTM.WordCertificate
