module

public import Rubik.Slotnet59Checked

/-! The physical row states and column turns of the slotnet61 appendix. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

def appendixWord (text : String) : List (Move 2) :=
  (parseReferenceWord text).getD []

def physicalBatch0 : List OneTurnStage := [
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "L' 2B2 L 2B U' B' 2L B U U' F' 2L' F U F' R2 2U R2 F D2 2R D2 L 2F L'",
    appendixWord "U2 2L' U2 R2 2U' R2",
    [[15, 17, 16, 21]], [[5, 8, 19, 14]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "U' D2 2L D2 U R 2B R' 2B2 L' 2F L L 2U L' D' 2F' D",
    appendixWord "D2 2L' D2 L2 2U L2",
    [[0, 21, 6, 17]], [[1, 23, 22, 14]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "U2 2L2 U2 L 2F' L' U F 2L' F' U' R2 2U R2 F D2 2R D2 F' R' 2B R",
    appendixWord "U2 2L' U2 R2 2U' R2",
    [[9, 16, 23, 15]], [[3, 12, 8, 18]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "L F' 2U' F L' L 2U L' L' F 2U' F' L F R 2D R' F' U2 2R U2 R2 2D R2",
    appendixWord "D2 2L' D2 L2 2U L2",
    [[7, 14, 16, 11]], [[6, 10, 18, 13]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "D2 2F D2 L' R2 2U R2 L D 2F' D' U 2L U' L' 2D L D' 2B' D R2 2U2 R2",
    appendixWord "U2 2L' U2 R2 2U' R2",
    [[2, 5, 14, 11]], [[3, 23, 9, 15]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "L2 2U L2 L2 F' B 2U' B' F L2 U2 B' 2R' B U2 L B' 2U B L' 2F' F' R' 2D2 R F D2 2L D2",
    appendixWord "D2 2L' D2 L2 2U L2",
    [[4, 21, 19, 18]], [[7, 10, 9, 22]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "U' F2 2L F2 U D2 2F2 D2 2B2 R' B' 2U' B R U' B 2L' B' U 2B2 U' L' R' 2B R L U",
    appendixWord "U2 2L' U2 R2 2U' R2",
    [[2, 17, 8, 15]], [[3, 4, 5, 10]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    appendixWord "L F 2U F' L' F2 R' 2D' R F2 D' 2F D F D2 2L D2 F' R2 B' 2D B R2",
    appendixWord "D2 2L' D2 L2 2U L2",
    [[0, 11, 16, 18]], [[4, 19, 12, 13]]⟩
]

def physicalBatch1 : List OneTurnStage := [
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "2B2 U' F' B 2L B' F U 2B U' 2L U L2 2D' L2 2F2 R D 2F2 D' R'",
    appendixWord "U2 2L' U2 R2 2U' R2",
    [[2, 12, 21, 11]], [[4, 23, 9, 20]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "L B' 2U B L' U' 2F' U D' 2L D L2 F 2U2 F' L2 D2 2L D2 L 2B' L' U 2B U'",
    appendixWord "D2 2L' D2 L2 2U L2",
    [[1, 23, 17, 7]], [[4, 13, 22, 12]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "L' 2B' L U' 2L U U2 F' 2L' F U2 U F2 2L2 F2 U' L B' 2D' B L' 2B2 F' R' 2U2 R F D2 2R D2",
    appendixWord "U2 2L' U2 R2 2U' R2",
    [[4, 6, 16, 17]], [[2, 10, 8, 5]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    appendixWord "D2 2B' D2 D' 2L D L F 2U F' L' U' 2F' U L2 2U L2 L 2U L' 2B2 U 2R2 U'",
    appendixWord "D2 2L' D2 L2 2U L2",
    [[7, 23, 9, 12]], [[0, 14, 21, 13]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "L2 2F L2 L D 2F D' L' R 2U R' R2 2U2 R2 U 2L' U' 2B U' R' 2B' R U",
    appendixWord "U2 2L' U2 R2 2U' R2",
    [[1, 2, 18, 15]], [[3, 20, 5, 4]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "U' L2 2F2 L2 U L' 2F L L2 2U L2 R2 2D R2 D 2B' D' U 2B U' 2F L' 2F' L",
    appendixWord "L2 2U L2 U 2R2 U'",
    [[1, 6, 14, 11]], [[0, 1, 13, 12]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "2B R' 2U R U2 F' B' 2L' B F U2 U2 2L U2 D 2F D' L 2F' L'",
    appendixWord "U2 2L' U2 R2 2U' R2",
    [[6, 12, 15, 18]], [[5, 19, 20, 23]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    appendixWord "L F' 2U' F L' U 2B U' B D' 2L' D B' L2 2U L2 U B 2R2 B' U' U2 2R U2 L2 F' B' 2U' B F L2",
    appendixWord "D2 2L' D2 L2 2U L2",
    [[1, 16, 18, 19]], [[7, 14, 10, 21]]⟩
]

def physicalBatch2 : List OneTurnStage := [
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "R' 2B2 R L' R' D' 2B2 D R L R' B' 2U2 B R R2 2U' R2 U2 F' B' 2L' B F U2",
    appendixWord "U' 2B' U R2 2U' R2",
    [[14, 18, 19, 17]], [[5, 15, 23, 19]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "B D 2L' D' B' L D 2B2 D' L' 2B 2F' D' 2L D F D2 2L D2 F' R2 B' 2D' B R2",
    appendixWord "D2 2L' D2 R 2B' R'",
    [[6, 18, 11, 16]], [[1, 7, 8, 18]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "L R' B' 2D' B R L' R 2U R' U2 2F U2 L' 2D2 L U' D' 2B' D U L 2F' L'",
    appendixWord "U' 2L2 U R2 2U' R2",
    [[3, 14, 4, 15]], [[5, 11, 16, 15]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    appendixWord "U2 F' 2R' F U2 R' 2D' R R2 2D2 R2 U 2B U' B D' 2L2 D B' U2 2R U2 L2 2U L2 U' 2R U",
    appendixWord "U 2B' U' L2 2U L2",
    [[8, 21, 9, 10]], [[0, 16, 13, 21]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "U' F D 2L D' F' U L R 2U' R' L' U2 D 2L' D' U2 R' 2U' R F' R2 2U R2 F",
    appendixWord "R2 2U2 R2 R' D' 2B2 D R",
    [[8, 14, 20, 10]], [[8, 17, 18, 14]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "L B' 2U' B L' L2 D' 2F' D L2 U 2B' U' L' F 2U2 F' L R' B 2D' B' R D2 2L D2",
    appendixWord "D2 2L' D2 L2 2U L2",
    [[6, 7, 11, 17]], [[3, 4, 18, 8]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "F D' 2R2 D F' R' 2U' R 2B2 U B' 2L2 B U' L2 F 2D F' L2 U2 B' 2L' B U2",
    appendixWord "L' D' 2B D L U' 2B' U",
    [[8, 15, 10, 19]], [[2, 8, 10, 16]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    appendixWord "U F B 2R' B' F' U' U' D' 2L' D U 2B U' 2F' U L2 2U' L2 L 2U' L' U' 2R' U",
    appendixWord "D2 2L' D2 L2 2U L2",
    [[7, 10, 17, 12]], [[1, 19, 8, 21]]⟩
]

def physicalBatch3 : List OneTurnStage := [
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "D 2R2 D' U L D 2F' D' L' U' D 2F' D' L 2D2 L' 2B2 U' L' 2B2 L 2B' U L' D' 2B D L U L 2F2 L' U' L' 2B L",
    appendixWord "L' 2B' L U L 2F2 L' U' L' D' 2B' D L U' 2B U2 L 2F2 L' U' L' D' 2B2 D L U2 2L2 U' L 2F2 L' U'",
    [[1, 2, 3, 4]], [[1, 3, 2, 4]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "L 2U' L2 2U L2 2U' L' R 2B' R' 2F U' L' D' 2F' D L U L 2B L' R D 2B2 D' R' U' 2R2 U R' 2F' R2 2B R'",
    appendixWord "R 2B' R2 2F R U' 2R2 U R D 2B2 D' R' L 2B' L' U 2B U' R D 2B' D' R' L' 2F' L 2B U 2B2 U'",
    [[0, 3, 6, 4]], [[1, 6, 7, 4]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "L' R 2U R' F 2D F' L R' 2B' R' 2U2 R2 U 2L2 U 2L2 U2 R' 2B R' 2U R2 B' D' 2R' D B R' 2B' R",
    appendixWord "R' 2B R B' D' 2R D B R2 2U' R2 B' D' 2R D B R2 2U' R 2B' R",
    [[1, 6, 2, 5]], [[2, 5, 4, 3]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    appendixWord "D' 2F' D U R 2B' R' 2R2 U2 R' 2F R U D2 2L2 D2 R D 2B2 D' 2B' R'",
    appendixWord "R 2B D 2B2 D' R' D2 2L2 D2 U' R' 2F' R U L2 2U L2 U 2R2 U' L2 2U' L2",
    [[1, 3, 6, 7]], [[0, 6, 7, 4]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "L' R' 2U2 R L2 R' 2U2 R L' U 2L2 U' R2 2U2 R2 2B' U' L' 2B L U L' 2B2 L R' 2B R",
    appendixWord "R' 2B' R L' 2B2 D' 2B2 D L U' 2B U R' 2B2 R",
    [[1, 6, 3, 4]], [[1, 6, 4, 2]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "R' 2F R U' 2R2 U R D 2B2 D' 2B R' D' 2F' D U R 2B' R' 2R2 U'",
    appendixWord "U 2R2 R 2B R' U' D' 2F D R 2B' R' L2 2U2 L' 2B L'",
    [[0, 6, 7, 4]], [[0, 6, 1, 7]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "L' 2B' L U' R' 2B' R U L 2F' L' D 2F' D' L' 2B D' 2B' D L U' 2L2 U",
    appendixWord "U' 2L2 U L' D' 2B D L R' 2B R",
    [[2, 4, 6, 5]], [[3, 4, 5, 6]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "R B 2U' B' R' D2 2R' D2 U' B2 2L' B2 U U2 F B 2L' B' F' U2 R B' 2U' B R' R2 2U2 R2",
    appendixWord "U2 2L' U2 L' 2B L",
    [[11, 18, 17, 15]], [[8, 10, 18, 9]]⟩
]

def physicalBatch4 : List OneTurnStage := [
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "U' F' 2L F U U' 2L U R' 2B R B D2 2R D2 B' F2 R2 2U R2 F2",
    appendixWord "U2 2L' U2 R' 2B' R",
    [[10, 11, 19, 17]], [[9, 15, 18, 11]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "U F 2L2 F' U' R' 2U' R D 2F D' 2B U2 B2 2L' B2 U2 R2 2U2 R2 2F R D 2F' D' R'",
    appendixWord "U2 2L' U2 L' 2B L",
    [[8, 16, 21, 15]], [[9, 12, 16, 11]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "L' F2 2D F2 L 2B' R' 2B R F D 2R2 D' F' U2 2L U2 R2 2U R2 U 2L U'",
    appendixWord "R2 2U2 R2 R' D' 2B2 D R",
    [[16, 21, 17, 18]], [[9, 19, 18, 17]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "R' B 2U B' R R2 B' 2U' B R2 U 2F' U' 2B B D2 2R2 D2 B' U2 B' 2L' B U2 L2 2D L2",
    appendixWord "U2 2L' U2 L' 2B L",
    [[8, 11, 10, 20]], [[11, 15, 16, 12]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    appendixWord "U 2R' U' R 2D' R' L2 B' 2U' B L2 D' 2L' D B D2 2L D2 B'",
    appendixWord "L D 2B2 D' L' D2 2L2 D2",
    [[9, 21, 18, 17]], [[9, 17, 19, 16]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "B' D' 2L' D B L B' 2U B L' R' B' 2D2 B R U2 2R' U2",
    appendixWord "U' R' 2F' R U",
    [[10, 18, 11, 12]], [[10, 19, 18, 12]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "U B D' 2L' D B' U' D2 2R D2 R' 2U R 2F' R D 2F D' R'",
    appendixWord "L D 2F D' L'",
    [[9, 15, 12, 10]], [[10, 15, 17, 12]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "L2 2F2 L2 R2 B 2U' B' R2 2B' L' F 2D2 F' L D2 2R' D2",
    appendixWord "R' 2B' R",
    [[15, 23, 19, 16]], [[12, 19, 16, 15]]⟩
]

def physicalBatch5 : List OneTurnStage := [
  ⟨singmaster backFace 2 .counterclockwise,
    appendixWord "2B2 U2 B' 2R B U2 R2 B' 2D B R2",
    appendixWord "U 2B' U'",
    [[10, 11, 17, 16]], [[11, 17, 16, 14]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "L 2U' L' 2B' F R2 2D R2 F' D2 2L' D2",
    appendixWord "R 2B' R'",
    [[8, 19, 18, 10]], [[8, 19, 18, 17]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    appendixWord "L 2U L' 2B' B' D 2L D' B R2 B' 2D B R2",
    appendixWord "L 2B L'",
    [[11, 22, 16, 19]], [[9, 19, 11, 22]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "R2 B' 2U B R2 D 2R2 D'",
    appendixWord "L' D' 2B' D L U' 2L2 U",
    [[9, 20, 18, 21]], [[9, 18, 21, 20]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D'",
    appendixWord "L' 2B L",
    [[8, 11, 12, 16]], [[8, 11, 12, 19]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "D2 2B2 D2 D2 2R' D2 R' 2U R 2F' R D 2F D' R'",
    appendixWord "R' 2B' R",
    [[9, 15, 12, 16]], [[9, 15, 21, 16]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "L R' 2U R L' 2B2 U B 2R2 B' U' R' 2D R U' 2F' U",
    appendixWord "U 2B' U'",
    [[10, 23, 13, 11]], [[10, 23, 13, 17]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    appendixWord "U F 2R F' U' R2 2B R' 2D2 R' F' R2 2D R2 F B' D2 2L D2 B U 2B' U' L2 2U' L2 2B2 U2 B' 2R B U2 R2 B' 2D B R2 L2 2U' L2",
    appendixWord "L2 2U L2 R2 B' 2D' B R2 U2 B' 2R' B U2 2B2 L2 2U2 L2 2B2 U2 B' 2R B U2 R2 B' 2D B R2 L2 2U L2",
    [[8, 9, 10, 11]], [[8, 10, 9, 11]]⟩
]

def physicalBatch6 : List OneTurnStage := [
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "R 2U' R 2F R2 F' R2 B' 2U2 B R2 F U2 2L' U2 L' 2D L R2 2U R2 U2 2L U2 L' 2B' L U2 2L U' L 2F2 L' U'",
    appendixWord "U L 2F2 L' U 2L' U2 L' 2B L U2 2L' U2 R2 2U' R2 D 2R2 D' R2 B' 2U' B 2U R2 U' 2L2 U R' D' 2B' D R",
    [[8, 9, 14, 12]], [[10, 12, 15, 14]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "U 2R U' D2 2L D2 F' D 2L' D' F R' 2D' R 2B R D 2B' D' R' D2 2L2 D2 R D 2B2 D' R'",
    appendixWord "R D 2B2 D' R' D2 2L2 D2 L 2B' L' R' B 2D' B' R D2 2L D2 U 2B' U' R D 2B' D' R'",
    [[8, 13, 11, 10]], [[8, 12, 14, 11]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "U' 2L' U 2B' R' 2U' R 2B F2 R' 2U R F2 D2 2R D' 2F D' L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' U2 2L' U2 L' 2B D' 2B2 D L U2 2L2 U2",
    appendixWord "L D 2F' D' L' U' 2L' U 2B' R' 2U' R 2B F2 R' 2U R F2 D2 2R D' 2F D' R' 2B R U2 2L U2 R' 2B' R",
    [[8, 12, 14, 9]], [[8, 14, 10, 11]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    appendixWord "R2 B' 2D2 B R2 L 2U2 F 2U' F' L' U2 2R U2 R' 2D2 R D 2B' D 2L2 D2 R D 2B2 D' R' U 2B' U'",
    appendixWord "U 2B U' R D 2B2 D' R' D2 2L2 D2 U 2B U' 2B' L' 2F L U 2B U' 2B' L' 2F L",
    [[8, 11, 9, 12]], [[8, 14, 13, 9]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "L2 F 2D F' L2 R' 2B R2 B' 2U2 B R' U2 2L' U2 L' 2D L R2 2U2 R2 L' D' 2B2 D L U' 2B U L' 2B L",
    appendixWord "L' 2B' L U' 2B' U L' D' 2B2 D L R' D' 2B D 2B' R",
    [[9, 11, 12, 10]], [[8, 12, 15, 11]]⟩,
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "U' D 2L' D' U F' D 2L' D' F R' 2D' R 2B R D 2B' D' R' U 2B U' R' B 2D' B' R D2 2L D2 U 2B' U' R D 2B' D' R'",
    appendixWord "U 2B' U' D2 2L' D2 R 2B' R' U 2B U' R 2B R'",
    [[8, 9, 12, 14]], [[9, 12, 13, 11]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    appendixWord "L F2 2U2 F2 L' B D2 2L' D2 B' F' D 2L2 D' F L2 B 2U B' L2 2F2 U' 2R2 U L 2U' L' 2B' F R2 2D R2 F' D2 2L' D2 U 2B U' R 2B R' D2 2L D2 R 2B R'",
    appendixWord "R 2B' R' D2 2L' D2 R 2B' R' U 2B' U' D2 2L D2 F R2 2D' R2 F' 2B L 2U L 2U L2 U 2R2 U' R 2B R' D2 2L D2 U 2B' U' L2 2U' L2",
    [[19, 23, 22, 21]], [[16, 22, 18, 21]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "L2 2F L2 U' 2L2 U R B 2U' B' R' 2B' L' F' 2D2 F L U2 B 2L B' U2 R' D' 2B D R U' 2B' U R' D' 2B' D R",
    appendixWord "R' D' 2B D R U' 2B U R' D' 2B' D R B' D' 2R D B R2 2U' R2 L2 2F2 L2 R2 B 2U' B' R2 2B' L' F 2D2 F' L D2 2R' D2 U' 2B' U R2 2U' R2",
    [[16, 19, 23, 21]], [[16, 23, 18, 17]]⟩
]

def physicalBatch7 : List OneTurnStage := [
  ⟨singmaster backFace 2 .clockwise,
    appendixWord "2B2 L 2U' L' F D2 2L' D2 F' B' D' 2L D B R2 2D' R2 U 2R2 U' L2 2U' L2 2B2 U2 B' 2R B U2 R2 B' 2D B R2 L2 2U L' 2B' L'",
    appendixWord "L 2B L 2U' L2 R2 B' 2D' B R2 U2 B' 2R' B U2 2B2 L2 2U L2 U 2R2 2B' U' L 2B L' R 2B' R'",
    [[16, 18, 21, 19]], [[17, 23, 18, 19]]⟩,
  ⟨singmaster backFace 2 .half,
    appendixWord "D' 2F' D R2 2D R2 2B' L F 2U2 F' L' D2 2L' D2 B D2 2L' D2 B' D' 2L D L2 B' 2U B L2 R 2D R' U 2R U2 L' 2F' L U L2 2U L2",
    appendixWord "L2 2U' L2 U' L' 2F L U2 2R' U' R 2D' R' L2 B' 2U' B L2 D' 2L' D B D2 2L D2 B' R2 B' 2D' B R2 U2 B' 2R' B U2 2B2 L2 2U' L2 2B2 U2 B' 2R B U2 R2 B' 2D B R2",
    [[16, 22], [17, 23]], [[16, 17], [19, 23]]⟩,
  ⟨singmaster frontFace 2 .clockwise,
    appendixWord "D' 2B2 D R B' 2U' B R' 2F L F' 2D2 F L' U2 B 2L B' U2 L' 2B L R' 2B R U2 2L2 U2 L' D' 2B2 D L",
    appendixWord "L' D' 2B2 D L U2 2L2 U2 R' 2B' R L' 2B' L D 2R2 D' R2 B' 2U' B R2 L' 2B' L R2 2U R2 B' D' 2R' D B R' 2B R",
    [[18, 21, 23, 19]], [[16, 19, 18, 23]]⟩,
  ⟨singmaster backFace 2 .counterclockwise,
    appendixWord "L B' 2U2 B2 2U' B' L' B' D2 2L' D2 B D' 2L2 D L 2B' 2U L' R 2B R' D2 2L D2 U 2B U' L2 2U' L2 D2 2L D2 R D 2B2 D' R' D2 2L2 D2",
    appendixWord "D2 2L2 D2 R D 2B2 D' R' D2 2L' D2 L2 2U L2 U 2B' U' D2 2L' D2 R 2B' R' L 2B' L 2U L2 U 2R2 U' L 2B L'",
    [[16, 17, 22, 19]], [[16, 23, 19, 21]]⟩,
  ⟨singmaster frontFace 2 .counterclockwise,
    appendixWord "L2 F' 2D2 F L2 2F' R 2U R' U2 D' 2L D U2 R B 2U' B' R2 2B R U' 2B' U L' D' 2B D L U L 2F2 L' U' L' 2B L R' 2B' R",
    appendixWord "R' 2B R L' 2B' L U L 2F2 L' U' L' D' 2B' D L U' 2B U2 L 2F2 L' U' D 2R2 D' R2 B' 2U' B R2 B' D' 2R D B R2 2U' R2",
    [[16, 20, 19, 18]], [[17, 18, 20, 21]]⟩
]

def physicalStages : List OneTurnStage :=
  physicalBatch0 ++ physicalBatch1 ++ physicalBatch2 ++ physicalBatch3 ++
    physicalBatch4 ++ physicalBatch5 ++ physicalBatch6 ++ physicalBatch7

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem physicalBatch0Checked :
    physicalBatch0.all OneTurnStage.checkReference = true := by decide +kernel

private theorem physicalBatch1Checked :
    physicalBatch1.all OneTurnStage.checkReference = true := by decide +kernel

private theorem physicalBatch2Checked :
    physicalBatch2.all OneTurnStage.checkReference = true := by decide +kernel

private theorem physicalBatch3Checked :
    physicalBatch3.all OneTurnStage.checkReference = true := by decide +kernel

private theorem physicalBatch4Checked :
    physicalBatch4.all OneTurnStage.checkReference = true := by decide +kernel

private theorem physicalBatch5Checked :
    physicalBatch5.all OneTurnStage.checkReference = true := by decide +kernel

private theorem physicalBatch6Checked :
    physicalBatch6.all OneTurnStage.checkReference = true := by decide +kernel

private theorem physicalBatch7Checked :
    physicalBatch7.all OneTurnStage.checkReference = true := by decide +kernel

theorem physicalStages_checked (t : OneTurnStage) (ht : t ∈ physicalStages) :
    t.checkReference = true := by
  apply List.all_eq_true.mp _ t ht
  simp only [physicalStages, List.all_append, physicalBatch0Checked, physicalBatch1Checked,
    physicalBatch2Checked, physicalBatch3Checked, physicalBatch4Checked, physicalBatch5Checked,
    physicalBatch6Checked, physicalBatch7Checked, Bool.and_self]

theorem physicalStages_length : physicalStages.length = 61 := by decide +kernel

private theorem column_word_card : (moved (physicalStages.map OneTurnStage.column)).card = 0 := by
  decide +kernel

/-- The unselected reference stickers see a sequence of cancelling column turns. -/
theorem physical_columns_cancel : eval permutation (physicalStages.map OneTurnStage.column) = 1 := by
  apply Equiv.ext
  intro s
  by_contra hne
  have hm := (mem_moved _ s).mpr hne
  rw [Finset.card_eq_zero.mp column_word_card] at hm
  exact Finset.notMem_empty _ hm

end Rubik.Cube.Slotnet61
