module

public import Rubik.Slotnet61LookaheadStage
import Mathlib.Tactic

/-! The sixteen inner switches of the 24-wire splitter and its seven finishing switches.
Check them independently of the eight opening switches. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Slotnet59 Network

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def frontSuffix : List OneTurnStage := [
  ⟨singmaster backFace 2 .half,
    rowWord% "R 2B R B' 2D' B R2 U2 B' 2R' B U2 2B2 U 2B U' L 2B' L' R 2B R'",
    rowWord% "U F B 2R' B' F' U2 D' 2L' D U 2B U' 2F' U L2 2U' L' 2U' L' U' 2R' R' 2F R U2 2R2 U' L2 2U' L2 2B2 U2 B' 2R B U2 R2 B' 2D B R' 2B R'",
    [[1, 10], [13, 14]], [[0, 3], [9, 12]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    rowWord% "R 2B R B' 2D' B R2 U2 B' 2R' B U2 2B2 U 2B U' L 2B' L' R 2B R'",
    rowWord% "R2 B' 2D' B R2 U2 B' 2R' B U2 2B2 R 2B' R' U' R' 2F R U L 2B D 2B2 D' L' D2 2L2 D2",
    [[1, 14, 10, 13]], [[6, 22, 11, 7]]⟩,
  ⟨singmaster frontFace 2 .half,
    rowWord% "D 2F' D' U2 2L U2 L2 B' 2D' B L2 2B L' F2 2D' F2 L U2 2L' U2 R' 2B' R U' 2L2 U R2 2U' R2",
    rowWord% "2B R' 2U R U2 F' B' 2L' B F 2L U2 D 2F D' L 2F' L2 2B' L2 D 2F' D' L' R' 2B' R",
    [[2, 9], [16, 17]], [[3, 12], [4, 8]]⟩,
  ⟨singmaster frontFace 2 .half,
    rowWord% "R2 2U R2 U' 2L2 U 2B R' 2U R U2 F' B' 2L' B F 2L U2 D 2F D' L 2F' D 2F' D' L'",
    rowWord% "L2 2F2 L2 R2 B 2U' B' R2 2B' L' F 2D2 F' L D2 2R' D2 U' 2B' U R2 2U' B' 2U B R2 D 2R2 D' R' 2B' R",
    [[3, 17], [6, 8]], [[2, 21], [12, 16]]⟩,
  ⟨singmaster backFace 2 .half,
    rowWord% "D2 2L D2 F R2 2D' R2 F' 2B L 2U L' U 2B U' D2 2L' D2 L2 2U L2 U 2B' U2 R' 2F R U",
    rowWord% "L 2U' L' 2B' F R2 2D R2 F' D2 2L' D2 U' R' 2F' R U R 2B R' U' R' 2F' R U",
    [[6, 22], [18, 19]], [[0, 23], [7, 21]]⟩,
  ⟨singmaster backFace 2 .half,
    rowWord% "U 2B' U' R 2B' R' L 2U' L' 2B' F R2 2D R2 F' D2 2L' D2 R 2B R' U 2B U'",
    rowWord% "D2 2L D2 F R2 2D' R2 F' 2B L 2U L' U' R' 2F' R U R 2B R' L 2B L' R 2B R' U' R' 2F' R U",
    [[0, 19], [18, 23]], [[6, 21], [7, 22]]⟩,
  ⟨singmaster backFace 2 .half,
    rowWord% "U' R' 2F R U D' 2F D L 2U' L2 2F' L 2B2 R 2B' R' U' D2 2L' D2 U",
    rowWord% "D2 2L D2 F R2 2D' R2 F' 2B L 2U L' R 2B R' L2 2U L2 U 2R2 U2 R' 2F2 R U",
    [[6, 18], [21, 23]], [[0, 7], [19, 22]]⟩,
  ⟨singmaster frontFace 2 .half,
    rowWord% "R2 2U2 R D' 2B2 D R L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' R' 2B R U' 2L2 U R2 2U' R2",
    rowWord% "L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' R2 2U2 R D' 2B2 D 2B R",
    [[5, 9], [8, 11]], [[2, 4], [15, 20]]⟩,
  ⟨singmaster frontFace 2 .half,
    rowWord% "R2 B' 2U B R2 D 2R2 D' R' D' 2B2 D R' 2U2 R2 U2 2L' U2 R' 2B' R",
    rowWord% "2B2 U' F' B 2L B' F U 2B U' 2L U L2 2D' L2 2F2 R D 2F2 D' R' L' 2B' L U' 2B' U R2 2U' R2 L' 2B L",
    [[4, 20], [5, 8]], [[2, 15], [9, 11]]⟩,
  ⟨singmaster frontFace 2 .half,
    rowWord% "L D 2F' D' L' R' 2B R U2 2L U2 L D 2F D' L' U2 2L' U2 R' 2B' R",
    rowWord% "D 2F' D' U2 2L U2 L2 B' 2D' B L2 2B L' F2 2D' F2 2B' D' 2B D L U' 2B' U R' 2B R",
    [[2, 5], [8, 15]], [[4, 9], [11, 20]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    rowWord% "L2 2U' L2 U 2B U' L2 2U' L2 D2 2L D2 U 2B' 2R2 R 2B R' U' D' 2F D R 2B' R' L2 2U2 L' 2B L' R 2B' R'",
    rowWord% "L 2B L 2U L2 U 2R2 U2 R' 2F' R U L 2B' L'",
    [[0, 12, 18, 7]], [[0, 23, 21, 17]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    rowWord% "U 2R2 R 2B R' U' D' 2F D R 2B' R' L2 2U2 L' 2B L' U' R' 2F' R U R 2B R' L 2B L' U 2B2 U'",
    rowWord% "D2 2L D2 F R2 2D' R2 F' 2B L 2U L' U 2B' U' L' 2F L 2F' U 2B' U' D 2B D' R2 2D' R2 L2 2U' L 2F' L U' L2 2F2 L2 U",
    [[0, 21, 12, 22]], [[6, 7, 19, 23]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    rowWord% "U' R' 2F R U L 2B' L 2U2 L2 R 2B R' D' 2F' D U R 2B' R' 2R2 U2 R' 2F R U",
    rowWord% "U 2B' U' L2 2U L 2F L 2F' U 2B' U' D 2B D' R2 2D' R2 L2 2U' L 2F' L U' L2 2F2 L2 U2 2B U'",
    [[0, 23, 7, 3]], [[1, 7, 23, 12]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    rowWord% "U2 2L' U2 R' 2B' R' 2U R2 U' 2B U R' D' 2B2 D R' 2U2 R2",
    rowWord% "U2 2L' U2 R2 2U' R2 U' F' 2L F 2L U R' 2B R B D2 2R D2 B' F2 R2 2U R2 F2 R' 2B D' 2B2 D R' 2U2 R2",
    [[4, 8, 14, 9]], [[5, 10, 11, 9]]⟩,
  ⟨singmaster frontFace 2 .half,
    rowWord% "U' 2B U L' D' 2B' D L R' D' 2B2 D R' 2U2 R2",
    rowWord% "L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' R' 2B' R' 2U R2 U' 2L2 U R' 2B R",
    [[2, 20], [5, 14]], [[4, 8], [11, 15]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    rowWord% "U2 2L' U2 L' 2B L2 D 2F' D' L2 2B' L R' 2B' R",
    rowWord% "U' F' 2L F 2L U R' 2B R B D2 2R D2 B' F2 R2 2U R2 F2 L' 2B' L U2 2L U2 R2 2U R2 U' 2B U L' 2B L",
    [[1, 5, 8, 3]], [[2, 11, 3, 5]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    rowWord% "D 2R2 D' U L D 2F' D' L' U' D 2F' D' L 2D2 L' 2B2 U' L' 2B2 L U L' D' 2B2 D L U2 2L2 U' L 2F2 L' U' L' 2B2 L R' 2B R",
    rowWord% "R' 2B' R L' 2B2 L U L 2F2 L' U 2L2 U2 L' D' 2B2 D L U L 2F2 L' U' L' D' 2B2 D L U2 2L2 U' L 2F2 L' U'",
    [[1, 4, 2, 6]], [[1, 3, 2, 4]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    rowWord% "L 2U' L2 2U L2 2U' L' R 2B' R' 2F U' L' D' 2F' D L U L 2B' L' D2 2L2 D2 L D 2B2 D' L'",
    rowWord% "L D 2B2 D' L' D2 2L2 D2 L 2B L2 2F' L 2B U 2B' U2 R' 2F' R U2 2B U'",
    [[0, 1, 7, 6]], [[0, 3, 4, 7]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    rowWord% "L' R 2U R' F 2D F' L R' 2B' R' 2U2 R2 U 2L2 U 2L2 U 2B' U L' D' 2B D L B' D' 2R D B R2 2U' R 2B' R L' 2B' L",
    rowWord% "L' 2B L R' 2B R' 2U R2 B' D' 2R' D B L' D' 2B' D L U' 2B U R' 2B R' 2U R2 U' 2L2 U R' 2B' R",
    [[1, 3, 4, 6]], [[2, 3, 6, 5]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    rowWord% "D' 2F' D U R 2B' R' 2R2 U' R 2B R' U' R' 2F R U R 2B' R' L 2B' L'",
    rowWord% "L 2B L' R 2B R' U' R' 2F' R U R 2B' R' U' R' 2F' R U R 2B' R'",
    [[0, 1, 4, 3]], [[0, 6, 1, 7]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    rowWord% "L' R' 2U2 R L2 R' 2U2 R L' U 2L2 U' R2 2U2 R2 2B' U' L' 2B L U L' 2B' L R' D' 2B' D R L' 2B' L",
    rowWord% "L' 2B L R' D' 2B D R L' 2B L R' D' 2B' D R",
    [[1, 2, 5, 4]], [[1, 6, 5, 2]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    rowWord% "R' 2F R U' 2R2 U R D 2B2 D' 2B' R' L 2B L'",
    rowWord% "L 2B' L' R 2B D 2B2 D' R' D2 2L2 D2",
    [[0, 3, 1, 6]], [[0, 3, 6, 7]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    rowWord% "L' 2B' L U' R' 2B' R U L 2F' L' D 2F' D' L' 2B' L R' D' 2B' D R L' 2B' L",
    rowWord% "L' 2B L R' D' 2B D R L' 2B D' 2B' D L U' 2B U L' 2B L",
    [[1, 2, 3, 4]], [[1, 2, 5, 3]]⟩]

-- Check each permutation separately to limit the kernel's working set.
set_option Elab.async false in
theorem frontSuffix_checked : frontSuffix.all stageCheck = true := by
  simp only [frontSuffix, List.all_cons, stageCheck, OneTurnStage.checkReference, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

end Rubik.Cube.Slotnet61.Lookahead
