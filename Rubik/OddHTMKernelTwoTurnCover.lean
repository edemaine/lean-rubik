module

public import Rubik.OddHTMRoutedPhase18Seeds
public import Rubik.OddHTMKernelCosetExtension
import Mathlib.Tactic

/-! A certificate of entry into the subgroup supplies a solution with at most
eighteen further turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

theorem solvedBy_of_phaseTwo_entry {g : PositionPerm} (reachable : g ∈ cubeGroup)
    {entry : List Turn} (enters : eval action entry * g ∈ phaseStabilizer) :
    SolvedBy (entry.length + 18) g := by
  let q : preservedPhase := ⟨eval action entry * g, mul_mem (word_mem_cubeGroup entry) reachable, enters⟩
  obtain ⟨solution, length, solves⟩ := PairedBitmap.Routed.phaseTwo_solvedBy_eighteen q
  refine ⟨entry ++ solution, by simpa only [List.length_append] using Nat.add_le_add_left length _, ?_⟩
  rw [eval_append, mul_assoc]
  exact solves

theorem solvedBy_twenty_of_two_turn_entry {g : PositionPerm} (reachable : g ∈ cubeGroup)
    {entry : List Turn} (short : entry.length ≤ 2) (enters : eval action entry * g ∈ phaseStabilizer) :
    SolvedBy 20 g :=
  solvedBy_mono (solvedBy_of_phaseTwo_entry reachable enters) (by omega)

end Rubik.Cube.Odd.HTM
