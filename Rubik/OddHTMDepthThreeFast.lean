module

public import Rubik.OddHTMDepthThree
public import Rubik.OddHTMShiftTable
public meta import Rubik.OddHTMDepthThree
public meta import Rubik.OddHTMShiftTable
public meta import Rubik.OddHTMPhaseTwo17
import Mathlib.Tactic

/-! Sixteen checked translations suffice for the cosets with shortest
phase-one entry of length three. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def depthThreeShiftExamples : List (List Turn × List Turn) :=
  let examples : List (List Nat × List Nat) := [
    ([0, 14, 17], [2, 14, 17]),
    ([12, 15, 6], [12, 15, 8]),
    ([3, 12, 15], [5, 12, 15]),
    ([12, 15, 9], [12, 15, 11]),
    ([12, 15, 3], [12, 15, 5]),
    ([0, 3, 6], [0, 3, 8]),
    ([0, 3, 12], [0, 3, 14]),
    ([12, 5, 15], [14, 5, 15]),
    ([12, 15, 0], [12, 15, 2]),
    ([0, 3, 9], [0, 3, 11]),
    ([3, 7, 4], [3, 10, 1]),
    ([0, 3, 15], [0, 3, 17]),
    ([15, 5, 11], [17, 5, 11]),
    ([0, 13, 4], [0, 16, 1]),
    ([15, 1, 16], [15, 4, 13]),
    ([12, 7, 16], [12, 10, 13])
  ]
  let decode := List.filterMap (fun i => turns[i]?)
  examples.map fun (a, b) => (decode a, decode b)

set_option maxRecDepth 8192 in
theorem shallowDepthThree_bucket_count : (shallowWordBuckets 3).length = 647 := by
  decide +native

set_option maxRecDepth 8192 in
theorem shallowShiftDepthThree_checked :
    checkDepthThreeKeys (shallowShiftKeys radius17Exceptions depthThreeShiftExamples 3) [] = true := by
  decide +native

theorem solvedBy_twenty_of_three_move_entry (w entry : List Turn) (hlen : entry.length ≤ 3)
    (hentry : phaseOne (eval action entry * eval action w) = phaseOne 1) :
    SolvedBy 20 (eval action w) := by
  have hcovered (v : List Turn)
      (hv : (shallowShiftKeys radius17Exceptions depthThreeShiftExamples 3).contains
        (jobIndex (jobKey v)) = true) : SolvedBy 20 (eval action v) :=
    shallowShiftKeys_sound radius17Exceptions_checked v hv
  simpa using checkDepthThreeKeys_sound hcovered shallowShiftDepthThree_checked w entry hlen hentry

end Rubik.Cube.Odd.HTM
