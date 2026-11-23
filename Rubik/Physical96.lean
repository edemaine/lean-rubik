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

/-- The words for the distinct ordered pairs used by Figure 4.7.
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
  | _ => []

def physical96Templates : List StageTemplate :=
  faceComparators.flatMap fun p =>
    ((comparisonWords p).zip (comparisonSwaps p)).map fun (word, swaps) =>
      ⟨parseReferenceWord word, swaps⟩

theorem physical96_length : physical96Templates.length = 96 := by decide +native

theorem physical96Swaps_eq : physical96Templates.map StageTemplate.swaps = sortnet96Swaps := by
  decide +native

theorem physical96_checks :
    physical96Templates.all StageTemplate.check = true ∧
    physical96Templates.all (fun t => checkQuiet t.word) = true ∧
    physical96Templates.all (fun t => t.word.length ≤ 40) = true := by
  decide +native

/-- The checked words have two slice turns at each of the two interior depths. -/
theorem physical96_depthCharges (stage : StageTemplate) (hs : stage ∈ physical96Templates) :
    stage.word.countP (fun t => t.2.1.1 == 1) = 2 ∧
    stage.word.countP (fun t => t.2.1.1 == 2) = 2 := by
  have hc : physical96Templates.all (fun t =>
      (t.word.countP (fun u => u.2.1.1 == 1) = 2) ∧
      (t.word.countP (fun u => u.2.1.1 == 2) = 2)) = true := by
    decide +native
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

end Rubik.Cube
