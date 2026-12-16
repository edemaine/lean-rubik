module

public import Rubik.Slotnet61LookaheadFrontSuffix
import Mathlib.Tactic

/-! Physical witnesses for the 24-wire split and its eight-wire finisher. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Slotnet59 Network

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def frontStages : List OneTurnStage := [
  ⟨singmaster frontFace 2 .counterclockwise,
    rowWord% "L D 2F' D' L' 2B R' 2U R U2 F' B' 2L' B F 2L U2 D 2F D' L 2F' L2 2B' L R' 2B' R",
    rowWord% "U' 2B U L' D' 2B' D L R D 2F2 D' R' 2F2 L2 2D L2 U' 2L' U 2B' U' F' B 2L' B' F U 2B2",
    [[4, 20, 6, 18]], [[2, 3, 11, 14]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    rowWord% "L 2B L 2U' L2 U 2B 2R2 R 2B R' U' D' 2F D R 2B' R' L2 2U2 L' 2B L' R 2B' R'",
    rowWord% "U' R' 2F2 R U R 2B R' L2 2U L2 U 2R2 U' R 2B R'",
    [[7, 12, 23, 9]], [[13, 21, 22, 14]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    rowWord% "D2 2B2 2R' D2 R' 2U R 2F' R D 2F D' R' D 2R2 D' R2 B' 2U' B R D' 2B2 D R' 2U2 R2 L' 2B L",
    rowWord% "D 2F' D' U2 2L U2 L2 B' 2D' B L2 2B L' F2 2D' F2 D' 2B' D L U' 2L2 U R' 2B' R L' 2B' L",
    [[6, 18, 21, 15]], [[11, 19, 12, 14]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    rowWord% "L2 2U' L2 U 2B U' R 2B R' U 2R2 R 2B R' U' D' 2F D R 2B' R' L2 2U2 L2",
    rowWord% "L F 2U F' L' F2 R' 2D' R F2 D' 2F D F D2 2L D2 F' R2 B' 2D B R2 D2 2B' D 2L D L F 2U F' L' U' 2F' U L2 2U L' 2U L' 2B2 U 2R2 U'",
    [[4, 22, 12, 17]], [[0, 10, 6, 3]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    rowWord% "L D 2F D' L2 F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' L' 2B' L2 D 2F' D' L' U2 2L' U2 R' 2B' R",
    rowWord% "L' 2B' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' R' 2B R U' 2L2 U R2 2U' R2 L' 2B' L",
    [[2, 6, 12, 16]], [[1, 20, 19, 14]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    rowWord% "U' R' 2F' R U L2 2U L2 U 2R2 U' R 2B R'",
    rowWord% "R2 B' 2D' B R2 B' D 2L' D' B 2B L 2U' L' U' R' 2F R U L 2B D 2B2 D' L' D2 2L2 D2 R 2B R'",
    [[1, 23, 13, 9]], [[0, 11, 19, 22]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    rowWord% "U2 2L' U2 L' 2B L D2 2R D2 L' F 2D2 F' L 2B R2 B 2U B' R2 L2 2F2 L2 D 2R2 D' R2 B' 2U' B R 2B R",
    rowWord% "R2 B' 2U B R2 D 2R2 2F' D' U2 2L U2 L2 B' 2D' B L2 2B L' F2 2D' F2 L R2 2U R2 U2 2L U2 L' 2B L",
    [[2, 3, 15, 16]], [[5, 6, 17, 10]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    rowWord% "U2 2R U2 R' B' 2D2 B R L B' 2U' B L' B' D' 2L D B U 2B' U' D2 2L' D2 R 2B' R' U 2B' U' R 2B R'",
    rowWord% "2B2 U2 B' 2R B U2 R2 B' 2D B R' 2B R' L 2B' L' U 2B U'",
    [[12, 13, 19, 14]], [[0, 10, 17, 1]]⟩,
  ⟨singmaster backFace 2 .half,
    rowWord% "U 2B U' R 2B R' U 2R2 U' L2 2U' L2 R 2B R'",
    rowWord% "U2 2R U2 R' B' 2D2 B R L B' 2U' B L' B' D' 2L D B U 2B2 U' R 2B R'",
    [[0, 17], [13, 14]], [[1, 10], [12, 19]]⟩,
  ⟨singmaster frontFace 2 .half,
    rowWord% "D2 2R D2 L' F 2D2 F' L 2B R2 B 2U B' R2 L2 2F2 L2 R' 2B' R' B' 2U B R2 D 2R2 D' R' 2B R L' 2B' L",
    rowWord% "L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' L D 2F' D' L' R' 2B2 R U' 2B' U R2 2U' R2",
    [[2, 15], [3, 16]], [[11, 19], [12, 17]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    rowWord% "U' R' 2F' R U R 2B R' D2 2L D2 L 2B' L' U 2B U' R 2B' R' L 2B L'",
    rowWord% "L 2B' L' D2 2L D2 F R2 2D' R2 F' 2B L 2U 2B' L' U 2B U' R 2B' R'",
    [[7, 21, 18, 8]], [[1, 13, 10, 14]]⟩,
  ⟨singmaster frontFace 2 .half,
    rowWord% "R2 2U R2 U2 2L U' 2L' U' R2 2U' R2 U2 2L' U2 F D 2R2 D' F' R' 2B' R 2B L' F2 2D' F2 L2 D 2F' D' L'",
    rowWord% "U' 2B' U R2 2U' R2 L' 2B' L2 D 2F2 D' L' R' 2B' R",
    [[2, 19], [5, 21]], [[3, 17], [12, 16]]⟩] ++ frontSuffix

-- Check each permutation separately to limit the kernel's working set.
set_option Elab.async false in
theorem frontStages_checked : frontStages.all stageCheck = true := by
  rw [frontStages, List.all_append, frontSuffix_checked, Bool.and_true]
  simp only [List.all_cons, stageCheck, OneTurnStage.checkReference, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

end Rubik.Cube.Slotnet61.Lookahead
