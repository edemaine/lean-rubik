module

public import Rubik.Sortnet96
public import Rubik.WholeCube
public meta import Rubik.Sortnet96
public meta import Rubik.Physical61Data
public meta import Rubik.ExceptionalBatch
import Mathlib.Tactic

/-! Geometric certification of the 96-stage sorting network. -/

@[expose] public section

namespace Rubik.Cube

open Network Filter

/-- The words for the ordered face pairs used by the two comparator schedules.
They are rotations or inverses of the representative words in
`sortnet96/solve96.cpp` in the paper's supplementary repository,
revision 41343d675d0716fbda48f849a53c8bd53f29a980. -/
def comparisonWords : Fin 6 × Fin 6 → List String
  | (0, 3) => ["R' 2F R' 3B' R 2F' R' 3B R2",
      "R' 3B U 2F' U' 3B' U 2F U' R",
      "R2 3B' R 2F R' 3B R 2F' R",
      "2F R' 3B' R 2F' R' 3B R",
      "R 2B U' 3F' U 2B' U' 3F U R'",
      "R 2F R' 3B' R 2F' R' 3B",
      "U2 2B U' 3F' U 2B' U' 3F U'",
      "3F R 2B' R' 3F' R 2B R'"]
  | (1, 4) => ["B2 2D' B' 3U B 2D B' 3U' B'",
      "L2 3D L 2U' L' 3D' L 2U L",
      "B 3U B 2D' B' 3U' B 2D B2",
      "B' 2D' B' 3U B 2D B' 3U' B2",
      "2U' L' 3D L 2U L' 3D' L",
      "2D' B' 3U B 2D B' 3U' B",
      "B 2D L' 3U' L 2D' L' 3U L B'",
      "B' 3D' B 2U B' 3D B 2U'"]
  | (2, 5) => ["F' D 2R' D' 3L D 2R D' 3L' F",
      "D F' 3L' F 2R F' 3L F 2R' D'",
      "F' 3L D 2R' D' 3L' D 2R D' F",
      "F 2L D' 3R' D 2L' D' 3R D F'",
      "D F 2R F' 3L' F 2R' F' 3L D'",
      "F D 2L D' 3R' D 2L' D' 3R F'",
      "F' 2R F' 3L' F 2R' F' 3L F2",
      "F 3L D 2R' D' 3L' D 2R D' F'"]
  | (0, 2) => ["U' F 2R' F' 3L F 2R F' 3L' U",
      "F U' 3L' U 2R U' 3L U 2R' F'",
      "U' 3L F 2R' F' 3L' F 2R F' U",
      "U 2L F' 3R' F 2L' F' 3R F U'",
      "F U 2R U' 3L' U 2R' U' 3L F'",
      "U F 2L F' 3R' F 2L' F' 3R U'",
      "U' 2R U' 3L' U 2R' U' 3L U2",
      "U 3L F 2R' F' 3L' F 2R F' U'"]
  | (1, 2) => ["F2 2D F' 3U' F 2D' F' 3U F'",
      "L2 3D' L 2U L' 3D L 2U' L",
      "F 3U' F 2D F' 3U F 2D' F2",
      "F' 2D F' 3U' F 2D' F' 3U F2",
      "2U L' 3D' L 2U' L' 3D L",
      "2D F' 3U' F 2D' F' 3U F",
      "F 2D' L' 3U L 2D L' 3U' L F'",
      "F' 3D F 2U' F' 3D' F 2U"]
  | (0, 1) => ["L 2F' L' 3B L 2F L' 3B'",
      "L 3B' U 2F U' 3B U 2F' U' L'",
      "3B L 2F' L' 3B' L 2F L'",
      "L2 2F' L' 3B L 2F L' 3B' L'",
      "L' 2B' U' 3F U 2B U' 3F' U L",
      "L' 2F' L' 3B L 2F L' 3B' L2",
      "2F U' 3B' U 2F' U' 3B U",
      "L2 3F' L 2B L' 3F L 2B' L"]
  | (3, 5) => ["R 2F D' 3B' D 2F' D' 3B D R'",
      "R 3B R 2F' R' 3B' R 2F R2",
      "R D' 3B' D 2F D' 3B D 2F' R'",
      "R D 2F D' 3B' D 2F' D' 3B R'",
      "R' 2F' R' 3B R 2F R' 3B' R2",
      "R' 2B' D' 3F D 2B D' 3F' D R",
      "D' R 2F' R' 3B R 2F R' 3B' D",
      "R' D' 3B' D 2F D' 3B D 2F' R"]
  | (4, 5) => ["B D 2R D' 3L' D 2R' D' 3L B'",
      "D' B' 3R' B 2L B' 3R B 2L' D",
      "B 3L' D 2R D' 3L D 2R' D' B'",
      "B' 2L' D' 3R D 2L D' 3R' D B",
      "D' B 2L B' 3R' B 2L' B' 3R D",
      "B' D 2L' D' 3R D 2L D' 3R' B",
      "B 2R' B' 3L B 2R B' 3L'",
      "B' 3L' D 2R D' 3L D 2R' D' B"]
  | (3, 4) => ["B2 2D B' 3U' B 2D' B' 3U B'",
      "R2 3D' R 2U R' 3D R 2U' R",
      "B 3U' B 2D B' 3U B 2D' B2",
      "B' 2D B' 3U' B 2D' B' 3U B2",
      "2U R' 3D' R 2U' R' 3D R",
      "2D B' 3U' B 2D' B' 3U B",
      "B 2D' R' 3U R 2D R' 3U' R B'",
      "B' 3D B 2U' B' 3D' B 2U"]
  | (2, 3) => ["R2 2D R' 3U' R 2D' R' 3U R'",
      "F2 3D' F 2U F' 3D F 2U' F",
      "R 3U' R 2D R' 3U R 2D' R2",
      "R' 2D R' 3U' R 2D' R' 3U R2",
      "2U F' 3D' F 2U' F' 3D F",
      "2D R' 3U' R 2D' R' 3U R",
      "R 2D' F' 3U F 2D F' 3U' F R'",
      "R' 3D R 2U' R' 3D' R 2U"]
  | (0, 4) => ["U B 2L' B' 3R B 2L B' 3R' U'",
      "B' U' 3L U 2R' U' 3L' U 2R B",
      "U 3R B 2L' B' 3R' B 2L B' U'",
      "U' 2R B' 3L' B 2R' B' 3L B U",
      "B' U 2R' U' 3L U 2R U' 3L' B",
      "U' B 2R B' 3L' B 2R' B' 3L U",
      "U 2L U' 3R' U 2L' U' 3R",
      "U' 3R B 2L' B' 3R' B 2L B' U"]
  | (0, 5) => ["2F2 D' 3B2 D 2F2 D' 3B2 D",
      "3B2 U 2F2 U' 3B2 U 2F2 U'",
      "D' 3B2 D 2F2 D' 3B2 D 2F2",
      "D 2F2 D' 3B2 D 2F2 D' 3B2",
      "U2 2F2 U' 3B2 U 2F2 U' 3B2 U'",
      "D2 2F2 D' 3B2 D 2F2 D' 3B2 D'",
      "U' 2R2 U' 3L2 U 2R2 U' 3L2 U2",
      "D 3F2 D 2B2 D' 3F2 D 2B2 D2"]
  | (1, 3) => ["R2 2D2 R' 3U2 R 2D2 R' 3U2 R'",
      "L2 3D2 L 2U2 L' 3D2 L 2U2 L",
      "R 3U2 R 2D2 R' 3U2 R 2D2 R2",
      "R' 2D2 R' 3U2 R 2D2 R' 3U2 R2",
      "2U2 L' 3D2 L 2U2 L' 3D2 L",
      "2D2 R' 3U2 R 2D2 R' 3U2 R",
      "L 2B2 L' 3F2 L 2B2 L' 3F2",
      "R' 3D2 R 2U2 R' 3D2 R 2U2"]
  | (1, 5) => ["L' 2F' D' 3B D 2F D' 3B' D L",
      "L' 3B' L 2F L' 3B L 2F'",
      "L' D' 3B D 2F' D' 3B' D 2F L",
      "L' D 2F' D' 3B D 2F D' 3B' L",
      "L 2F L' 3B' L 2F' L' 3B",
      "L 2B D' 3F' D 2B' D' 3F D L'",
      "D L 2B' L' 3F L 2B L' 3F' D'",
      "L D' 3B D 2F' D' 3B' D 2F L'"]
  | (2, 4) => ["B2 2D2 B' 3U2 B 2D2 B' 3U2 B'",
      "F2 3D2 F 2U2 F' 3D2 F 2U2 F",
      "B 3U2 B 2D2 B' 3U2 B 2D2 B2",
      "B' 2D2 B' 3U2 B 2D2 B' 3U2 B2",
      "2U2 F' 3D2 F 2U2 F' 3D2 F",
      "2D2 B' 3U2 B 2D2 B' 3U2 B",
      "F 2L2 F' 3R2 F 2L2 F' 3R2",
      "B' 3D2 B 2U2 B' 3D2 B 2U2"]
  | _ => []

/-- Packed transcriptions of the eight turn lists for each comparator. -/
def packedComparisonWords : Fin 6 × Fin 6 → List (List (Move 2))
  | (0, 3) => [unpackReferenceWord 9 0x15427b03d27227,
      unpackReferenceWord 10 0xe4200d24b00427,
      unpackReferenceWord 9 0x3b03427203d15,
      unpackReferenceWord 8 0xd09ec0f49c8,
      unpackReferenceWord 10 0x9c03a4b80ca4283,
      unpackReferenceWord 8 0x427b03d27203,
      unpackReferenceWord 9 0x243a4b80ca4292,
      unpackReferenceWord 8 0x9ca0f29ee0ce]
  | (1, 4) => [unpackReferenceWord 9 0x28c282c4328bd6,
      unpackReferenceWord 9 0x1181d65a81453,
      unpackReferenceWord 9 0x162c4c28bc4304,
      unpackReferenceWord 9 0x16c282c4328be8,
      unpackReferenceWord 8 0x7594605196a,
      unpackReferenceWord 8 0x130a0b10ca2f,
      unpackReferenceWord 10 0xa01325bc1c252c4,
      unpackReferenceWord 8 0xa84468184d68]
  | (2, 5) => [unpackReferenceWord 10 0xb1a4914da6d166,
      unpackReferenceWord 10 0xa6d08d9890b1985,
      unpackReferenceWord 10 0xa9245c69b45366,
      unpackReferenceWord 10 0x9853e9ac5ce91c2,
      unpackReferenceWord 10 0xa4d9ad0b1989085,
      unpackReferenceWord 10 0x98fa6b173a47142,
      unpackReferenceWord 9 0x14366b42c66266,
      unpackReferenceWord 10 0x9a9245c69b45342]
  | (0, 2) => [unpackReferenceWord 10 0x3198908d9ad0a4,
      unpackReferenceWord 10 0x9ad00d909031902,
      unpackReferenceWord 10 0x26242c66b42364,
      unpackReferenceWord 10 0x9023e6ac2ce61c0,
      unpackReferenceWord 10 0x98d92d031909002,
      unpackReferenceWord 10 0x90f9ab0b3987080,
      unpackReferenceWord 9 0x12364b40c64264,
      unpackReferenceWord 10 0x926242c66b42340]
  | (1, 2) => [unpackReferenceWord 9 0x26326bc2c262d4,
      unpackReferenceWord 9 0x1a81465181d53,
      unpackReferenceWord 9 0x14bc23262c2c02,
      unpackReferenceWord 9 0x14326bc2c262e6,
      unpackReferenceWord 8 0x5196a075946,
      unpackReferenceWord 8 0x8c9af0b098b,
      unpackReferenceWord 10 0x981c252c1325bc2,
      unpackReferenceWord 8 0x182d66a82466]
  | (0, 1) => [unpackReferenceWord 8 0xd25201425b01,
      unpackReferenceWord 10 0x964b00424200d01,
      unpackReferenceWord 8 0x94807496c050,
      unpackReferenceWord 9 0x25d25201425b13,
      unpackReferenceWord 10 0x40ca42803a4ba5,
      unpackReferenceWord 9 0x13d25201425b25,
      unpackReferenceWord 8 0x1092c034908,
      unpackReferenceWord 9 0x1b813a5281c93]
  | (3, 5) => [unpackReferenceWord 10 0x9c5429b05d29203,
      unpackReferenceWord 9 0x15203d27b03403,
      unpackReferenceWord 10 0x9ec150a48174a43,
      unpackReferenceWord 10 0x9d0a6c174a48143,
      unpackReferenceWord 9 0x15d27203427b27,
      unpackReferenceWord 10 0xc5ca92853a9ba7,
      unpackReferenceWord 10 0x1749c80d09ec0e9,
      unpackReferenceWord 10 0xec150a48174a67]
  | (4, 5) => [unpackReferenceWord 10 0xa0da6d171a49144,
      unpackReferenceWord 10 0x16b10fa07133a29,
      unpackReferenceWord 10 0xa29b45369245c44,
      unpackReferenceWord 10 0x105ce91c53e9ae8,
      unpackReferenceWord 10 0x14fa2b133a07129,
      unpackReferenceWord 10 0x133a4714fa6b168,
      unpackReferenceWord 8 0xc68244368b44,
      unpackReferenceWord 10 0x129b45369245c68]
  | (3, 4) => [unpackReferenceWord 9 0x28328bc4c282d6,
      unpackReferenceWord 9 0x3a83467183d55,
      unpackReferenceWord 9 0x16bc43282c4c04,
      unpackReferenceWord 9 0x16328bc4c282e8,
      unpackReferenceWord 8 0xd19ea0f59c6,
      unpackReferenceWord 8 0x10ca2f130a0b,
      unpackReferenceWord 10 0xa03c272c3327bc4,
      unpackReferenceWord 8 0x184d68a84468]
  | (2, 3) => [unpackReferenceWord 9 0x27327bc3c272d5,
      unpackReferenceWord 9 0x2a82466182d54,
      unpackReferenceWord 9 0x15bc33272c3c03,
      unpackReferenceWord 9 0x15327bc3c272e7,
      unpackReferenceWord 8 0x919aa0b5986,
      unpackReferenceWord 8 0xcc9ef0f09cb,
      unpackReferenceWord 10 0x9c2c262c2326bc3,
      unpackReferenceWord 8 0x183d67a83467]
  | (0, 4) => [unpackReferenceWord 10 0x933a0710fa2b100,
      unpackReferenceWord 10 0x10903192d00d928,
      unpackReferenceWord 10 0x9281c4ce8ac43c0,
      unpackReferenceWord 10 0x4368b44c68264,
      unpackReferenceWord 10 0x13190900d92d028,
      unpackReferenceWord 10 0xda2d131a09124,
      unpackReferenceWord 8 0x3e4ac0ce41c0,
      unpackReferenceWord 10 0x281c4ce8ac43e4]
  | (0, 5) => [unpackReferenceWord 8 0x162a5a162a5a,
      unpackReferenceWord 8 0x91a02291a022,
      unpackReferenceWord 8 0x6858a96858a9,
      unpackReferenceWord 8 0x8a96858a9685,
      unpackReferenceWord 9 0x248a46808a4692,
      unpackReferenceWord 9 0x298a96858a9697,
      unpackReferenceWord 9 0x127e46c07e46e4,
      unpackReferenceWord 9 0x17705829705805]
  | (1, 3) => [unpackReferenceWord 9 0x277a77437a7755,
      unpackReferenceWord 9 0x16018e56018d3,
      unpackReferenceWord 9 0x157437a7743783,
      unpackReferenceWord 9 0x157a77437a7767,
      unpackReferenceWord 8 0x63958063958,
      unpackReferenceWord 8 0xde9dd0de9dd,
      unpackReferenceWord 8 0x825701825701,
      unpackReferenceWord 8 0x6038e76038e7]
  | (1, 5) => [unpackReferenceWord 10 0x45d29205429b25,
      unpackReferenceWord 8 0xb01425201d25,
      unpackReferenceWord 10 0x48174a6c150a65,
      unpackReferenceWord 10 0x74a48150a6c165,
      unpackReferenceWord 8 0x425b01d25201,
      unpackReferenceWord 10 0x9453a9b85ca9281,
      unpackReferenceWord 10 0xa7294a04e96e045,
      unpackReferenceWord 10 0x948174a6c150a41]
  | (2, 4) => [unpackReferenceWord 9 0x287a87447a8756,
      unpackReferenceWord 9 0x26028e66028d4,
      unpackReferenceWord 9 0x167447a8744784,
      unpackReferenceWord 9 0x167a87447a8768,
      unpackReferenceWord 8 0xa39980a3998,
      unpackReferenceWord 8 0x11ea1d11ea1d,
      unpackReferenceWord 8 0x866642866642,
      unpackReferenceWord 8 0x6048e86048e8]
  | _ => []

def comparisonTemplates (p : Fin 6 × Fin 6) : List StageTemplate :=
  ((packedComparisonWords p).zip (comparisonSwaps p)).map fun (word, swaps) =>
    ⟨some word, swaps⟩

def physical96Templates : List StageTemplate := faceComparators.flatMap comparisonTemplates

def physical120Templates : List StageTemplate := allFaceComparators.flatMap comparisonTemplates

theorem physical96_length : physical96Templates.length = 96 := by decide +kernel

theorem physical120_length : physical120Templates.length = 120 := by decide +kernel

theorem physical96Swaps_eq : physical96Templates.map StageTemplate.swaps = sortnet96Swaps := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem comparisonTemplates_check (a b : Fin 6) :
    (comparisonTemplates (a, b)).all
      (fun t => t.check && checkQuiet t.word && decide (t.word.length ≤ 40)) = true := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem comparisonSchedule_checks (pairs : List (Fin 6 × Fin 6)) :
    (pairs.flatMap comparisonTemplates).all StageTemplate.check = true ∧
    (pairs.flatMap comparisonTemplates).all (fun t => checkQuiet t.word) = true ∧
    (pairs.flatMap comparisonTemplates).all (fun t => t.word.length ≤ 40) = true := by
  have ht (t : StageTemplate) (ht : t ∈ pairs.flatMap comparisonTemplates) :
      (t.check = true ∧ checkQuiet t.word = true) ∧ t.word.length ≤ 40 := by
    obtain ⟨⟨a, b⟩, _, hm⟩ := List.mem_flatMap.mp ht
    have hc := List.all_eq_true.mp (comparisonTemplates_check a b) t hm
    simpa only [Bool.and_eq_true_iff, decide_eq_true_eq] using hc
  exact ⟨List.all_eq_true.mpr (fun t hm => (ht t hm).1.1),
    List.all_eq_true.mpr (fun t hm => (ht t hm).1.2),
    List.all_eq_true.mpr (fun t hm => decide_eq_true (ht t hm).2)⟩

theorem physical96_checks :
    physical96Templates.all StageTemplate.check = true ∧
    physical96Templates.all (fun t => checkQuiet t.word) = true ∧
    physical96Templates.all (fun t => t.word.length ≤ 40) = true :=
  comparisonSchedule_checks faceComparators

/-- The checked words have two slice turns at each of the two interior depths. -/
theorem physical96_depthCharges (stage : StageTemplate) (hs : stage ∈ physical96Templates) :
    stage.word.countP (fun t => t.2.1.1 == 1) = 2 ∧
    stage.word.countP (fun t => t.2.1.1 == 2) = 2 := by
  have hc : physical96Templates.all (fun t =>
      (t.word.countP (fun u => u.2.1.1 == 1) = 2) ∧
      (t.word.countP (fun u => u.2.1.1 == 2) = 2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc stage hs)

def certified96 : CertifiedSchedule where
  templates := physical96Templates
  geometry := physical96_checks.1
  quiet := physical96_checks.2.1
  lengths := physical96_checks.2.2
  sorts q hq := by rw [physical96Swaps_eq]; exact sortnet96_sorts q hq

/-- Sortnet96 solves every sufficiently large reachable even cube with
leading slice-turn coefficient 48. -/
theorem even_cube_upper_sortnet96 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (48 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  have hlen : certified96.templates.length = 96 := physical96_length
  have heq : ((96 : ℕ) : ℝ) / 2 = 48 := by norm_num
  simpa only [hlen, heq] using certified96.upper ε hε

theorem physical120Swaps_eq : physical120Templates.map StageTemplate.swaps =
    allFaceComparators.flatMap comparisonSwaps := by
  decide +kernel

theorem physical120_checks :
    physical120Templates.all StageTemplate.check = true ∧
    physical120Templates.all (fun t => checkQuiet t.word) = true ∧
    physical120Templates.all (fun t => t.word.length ≤ 40) = true :=
  comparisonSchedule_checks allFaceComparators

def certified120 : CertifiedSchedule where
  templates := physical120Templates
  geometry := physical120_checks.1
  quiet := physical120_checks.2.1
  lengths := physical120_checks.2.2
  sorts q hq := by rw [physical120Swaps_eq]; exact allFaceComparators_sorts q hq

/-- The fifteen-comparison schedule from §4.6 has leading coefficient 60. -/
theorem even_cube_upper_sortnet120 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (60 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  have hlen : certified120.templates.length = 120 := physical120_length
  have heq : ((120 : ℕ) : ℝ) / 2 = 60 := by norm_num
  simpa only [hlen, heq] using certified120.upper ε hε

end Rubik.Cube
