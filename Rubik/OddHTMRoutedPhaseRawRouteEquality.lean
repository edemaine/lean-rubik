module

public import Rubik.OddHTMRoutedPhaseRawFastRoute

/-! A checked raw route is determined by its action on edge ranks. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network

private theorem applyLaneStage_testBit_outside {width i : Nat} (stage : BitRouteStage) (bits : Nat)
    (bound : stage.lower <<< stage.distance < 2 ^ width) (outside : width ≤ i) :
    (applyLaneStage stage bits).testBit i = bits.testBit i := by
  have powerBound : 2 ^ width ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) outside
  have low : stage.lower.testBit i = false :=
    Nat.testBit_eq_false_of_lt <| Nat.le_shiftLeft.trans_lt (bound.trans_le powerBound)
  have high : (stage.lower <<< stage.distance).testBit i = false :=
    Nat.testBit_eq_false_of_lt (bound.trans_le powerBound)
  unfold applyLaneStage
  simp only [Nat.testBit_xor, Nat.testBit_and, low, Bool.and_false, Bool.xor_false]
  by_cases distance : stage.distance ≤ i
  · simp only [Nat.testBit_shiftLeft, decide_eq_true distance, Bool.true_and] at high
    simp only [Nat.testBit_shiftLeft, decide_eq_true distance, Bool.true_and, Nat.testBit_and, high,
      Bool.and_false, Bool.xor_false]
  · simp only [Nat.testBit_shiftLeft, decide_eq_false distance, Bool.false_and, Bool.xor_false]

private theorem applyLaneRoute_testBit_outside {width i : Nat} (stages : List BitRouteStage) (bits : Nat)
    (bounds : ∀ stage ∈ stages, stage.lower <<< stage.distance < 2 ^ width) (outside : width ≤ i) :
    (applyLaneRoute stages bits).testBit i = bits.testBit i := by
  induction stages generalizing bits with
  | nil => rfl
  | cons stage rest ih =>
    change (applyLaneRoute rest (applyLaneStage stage bits)).testBit i = bits.testBit i
    rw [ih _ (fun s used => bounds s (List.mem_cons_of_mem _ used))]
    exact applyLaneStage_testBit_outside stage bits (bounds stage List.mem_cons_self) outside

/-- Routes with the same certified edge permutation agree on every bitmap. -/
theorem RawColumnRoute.applyFast_eq_of_valid {first second : RawColumnRoute} {f : Fin 40320 → Fin 40320}
    (hfirst : first.Valid f) (hsecond : second.Valid f) (bits : Nat) : first.applyFast bits = second.applyFast bits := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < 40320
  · let edge : Fin 40320 := ⟨i, inside⟩
    change (first.applyFast bits).testBit edge.val = (second.applyFast bits).testBit edge.val
    rw [first.applyFast_eq hfirst, second.applyFast_eq hsecond,
      first.apply_testBit hfirst, second.apply_testBit hsecond]
  · exact (applyLaneRoute_testBit_outside first.stages bits hfirst.bounds (Nat.le_of_not_gt inside)).trans
      (applyLaneRoute_testBit_outside second.stages bits hsecond.bounds (Nat.le_of_not_gt inside)).symm

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
