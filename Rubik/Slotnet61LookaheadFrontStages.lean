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
    rowWord% "L' 2B2 L D 2R2 D' R2 B' 2U' B R2 U' 2L2 U R2 2U' R2",
    rowWord% "L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' L' D' 2B' D L U' 2L2 U L D 2F' D' L'",
    [[14, 21, 17, 23]], [[6, 12, 11, 15]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    rowWord% "R2 B' 2D' B R2 B' D 2L' D' B 2B L 2U' L' U 2B U' L D 2B2 D' L' D2 2L2 D2 U 2B U'",
    rowWord% "U2 2R U2 R' B' 2D2 B R L B' 2U' B L' B' D' 2L D B R 2B R' U 2B' U' L 2B L'",
    [[4, 11, 9, 19]], [[1, 22, 8, 7]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    rowWord% "U' 2B' U R2 2U' R2 L' D' 2B' D L U' 2L2 U L D 2F D' L' R' 2B' R",
    rowWord% "R D 2F' D' R' 2F R' 2U' R D2 2R 2B2 D2 L' 2B L2 D 2F' D' L' R' 2B' R L' 2B L",
    [[2, 12, 17, 4]], [[3, 5, 10, 14]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    rowWord% "R 2B R' L 2B' L' U2 2R U2 R' B' 2D2 B R L B' 2U' B L' B' D' 2L D B U 2B U' R 2B' R'",
    rowWord% "2B2 U2 B' 2R B U2 R2 B' 2D B R2 L 2B' L' U 2B U' D2 2L' D2 R 2B' R' L 2B L' U 2B U'",
    [[7, 13, 12, 16]], [[0, 22, 23, 11]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    rowWord% "L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' R2 2U R2 L' 2B L",
    rowWord% "L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' U' 2L2 U R2 2U' R2 L' 2B2 L2 D 2F' D' L'",
    [[8, 17, 12, 19]], [[1, 18, 20, 23]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    rowWord% "2B2 U2 B' 2R B U2 R2 B' 2D B R2 U 2R2 U' L2 2U2 L2 D2 2L D2 U 2B U' L 2B L'",
    rowWord% "D2 2L D2 F R2 2D' R2 F' 2B L 2U 2B' L' U 2R2 U' L2 2U' L2 U 2B U2 R' 2F' R U L 2B' L'",
    [[4, 17, 8, 16]], [[0, 13, 21, 19]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    rowWord% "U' 2B' U R2 2U' R2 L' 2B' L U2 2L U2 L' 2B' L2 D 2F' D' L'",
    rowWord% "R' 2B' R U B D' 2L' D B' U' D2 2R D2 R' 2U R 2F' R D 2F D' R2 2B' R",
    [[2, 3, 18, 9]], [[5, 10, 23, 14]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    rowWord% "B' D' 2L' D B L B' 2U B L' R' B' 2D2 B R U2 2R' U' 2B U' R 2B R' U 2B' U'",
    rowWord% "R2 B' 2D' B R2 B' D 2L' D' B 2B L 2U' L' U 2B' U' L 2B' L 2U2 L2 R 2B R' D' 2F' D U R 2B' R' 2R2 2B U2 R' 2F R U",
    [[1, 12, 10, 9]], [[0, 14, 3, 13]]⟩] ++ frontSuffix

-- Check each permutation separately to limit the kernel's working set.
set_option Elab.async false in
theorem frontStages_checked : frontStages.all stageCheck = true := by
  rw [frontStages, List.all_append, frontSuffix_checked, Bool.and_true]
  simp only [List.all_cons, stageCheck, OneTurnStage.checkReference, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

end Rubik.Cube.Slotnet61.Lookahead
