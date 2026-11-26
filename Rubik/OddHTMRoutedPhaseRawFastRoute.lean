module

public import Rubik.OddHTMRoutedPhaseRawColumns
public import Rubik.OddHTMRoutedPhaseSparse

/-! A route on one column bitmap can use the swap masks directly. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network

def RawColumnRoute.applyFast (route : RawColumnRoute) (bits : Nat) : Nat :=
  applyLaneRoute route.stages bits

private theorem spreadRawMask {width mask : Nat} (positive : 0 < width)
    (bound : mask < 2 ^ width) : spreadRows width 1 mask = mask := by
  have divisor : 0 < 2 ^ width - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt positive))
  simp only [spreadRows, pow_one, Nat.mod_eq_of_lt bound, Nat.div_self divisor, Nat.mul_one]

private theorem applyRawColumnStage_eq {width : Nat} (positive : 0 < width) (stage : BitRouteStage)
    (bits : Nat) (bound : stage.lower <<< stage.distance < 2 ^ width) :
    applyLaneStage stage bits = applyRowsStage width 1 stage bits := by
  unfold applyLaneStage applyRowsStage
  rw [spreadRawMask positive (Nat.le_shiftLeft.trans_lt bound), spreadRawMask positive bound]
  dsimp only
  congr 1
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : stage.distance ≤ j
  · simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor,
      Nat.testBit_shiftRight, decide_eq_true h, Bool.true_and, Nat.add_sub_of_le h]
  · simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor,
      decide_eq_false h, Bool.false_and, Bool.and_false]

theorem applySingleRowRoute_eq {width : Nat} (positive : 0 < width) (stages : List BitRouteStage)
    (bound : ∀ s ∈ stages, s.lower <<< s.distance < 2 ^ width)
    (value : Nat) : applyLaneRoute stages value = applyRowsRoute width 1 stages value := by
  induction stages generalizing value with
  | nil => rfl
  | cons s rest ih =>
    change applyLaneRoute rest (applyLaneStage s value) =
      applyRowsRoute width 1 rest (applyRowsStage width 1 s value)
    rw [applyRawColumnStage_eq positive s value (bound s List.mem_cons_self)]
    exact ih (fun t member => bound t (List.mem_cons_of_mem s member)) _

theorem RawColumnRoute.applyFast_eq {route : RawColumnRoute} {f : Fin 40320 → Fin 40320}
    (valid : route.Valid f) (bits : Nat) : route.applyFast bits = route.apply bits :=
  applySingleRowRoute_eq (by decide : 0 < 40320) route.stages valid.bounds bits

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
