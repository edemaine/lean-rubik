module

public import Rubik.WholeCube
public import Rubik.Permnet72Color
public meta import Rubik.Physical61Data
public meta import Rubik.ExceptionalBatch
public meta import Rubik.Permnet72
import Mathlib.Tactic

/-! The geometric certificates for the 72-stage schedule. -/

@[expose] public section

namespace Rubik.Cube

open Network Filter

-- Words from brobdicube/nets/P72 in the paper's supplementary repository,
-- revision 41343d675d0716fbda48f849a53c8bd53f29a980. The files give the
-- stages in reverse application order.

def words24to12 : List String :=
  ["B 2D2 B' 3U' B 2D2 B' 3U",
   "U2 D 2L D' 3F' D 2L' D' 3F U2",
   "L2 3F L 2B2 L' 3F' L 2B2 L",
   "R2 3F R 2D2 R' 3F' R 2D2 R",
   "F D2 B 2U B' 3L' B 2U' B' 3L D2 F'",
   "B2 3R2 B 2D' B' 3R2 B 2D B",
   "R' 2B R' 3F2 R 2B' R' 3F2 R2",
   "F 3L2 F 2R2 F' 3L2 F 2R2 F2",
   "D' 2R' D' 3L' D 2R D' 3L D2",
   "F2 3D' F 2U F' 3D F 2U' F",
   "2F' U' 3B U 2F U' 3B' U",
   "R' 2U' R' 3D' R 2U R' 3D R2",
   "F' 2L2 F' 3R F 2L2 F' 3R' F2",
   "L2 2U2 L' 3D L 2U2 L' 3D' L'",
   "3L' F 2R F' 3L F 2R' F'",
   "R2 3D R 2U R' 3D' R 2U' R",
   "B' 2U' B' 3D2 B 2U B' 3D2 B2",
   "R2 B 2U' B' 3D2 B 2U B' 3D2 R2",
   "B 2D' B' 3R B 2D B' 3R'",
   "D2 2L' D' 3R2 D 2L D' 3R2 D'",
   "L2 2D2 L' 3U' L 2D2 L' 3U L'",
   "R 3B U 2F' U' 3B' U 2F U' R'",
   "D2 L 2B' L' 3F2 L 2B L' 3F2 D2",
   "F2 2U2 F' 3D' F 2U2 F' 3D F'",
   "L' 3U L 2B2 L' 3U' L 2B2",
   "B 2R' U' 3L U 2R U' 3L' U B'",
   "F2 3U2 F 2L F' 3U2 F 2L' F",
   "B' 2U2 B' 3D B 2U2 B' 3D' B2",
   "R' F 2D' F' 3U F 2D F' 3U' R",
   "D 2B2 D' 3F D 2B2 D' 3F'",
   "L2 3D2 L 2U2 L' 3D2 L 2U2 L",
   "U' 2F' U' 3B2 U 2F U' 3B2 U2"]

def words12to4Left : List String :=
  ["F2 2R' F' 3L F 2R F' 3L' F'",
   "2L F' 3R' F 2L' F' 3R F",
   "U' 3F U 2B' U' 3F' U 2B",
   "L2 3B L 2F' L' 3B' L 2F L",
   "L U 2F U' 3B' U 2F' U' 3B L'",
   "F' L' 3U L 2D' L' 3U' L 2D F",
   "U L 2B L' 3F' L 2B' L' 3F U'",
   "2F' L' 3B L 2F L' 3B' L",
   "U 2R U' 3L' U 2R' U' 3L",
   "F 2U L' 3D' L 2U' L' 3D L F'",
   "L' F 2D F' 3U' F 2D' F' 3U L",
   "F 3U L 2D' L' 3U' L 2D L' F'",
   "F 2R' F' 3L F 2R F' 3L'",
   "F U 2L' U' 3R U 2L U' 3R' F'",
   "F' 2U L' 3D' L 2U' L' 3D L F",
   "F' 2L F' 3R' F 2L' F' 3R F2",
   "U' 2L' U' 3R U 2L U' 3R' U2",
   "U L 2B L' 3F' L 2B' L' 3F U'",
   "L 3B L 2F' L' 3B' L 2F L2",
   "U2 2F U' 3B' U 2F' U' 3B U'"]

def words12to4Right : List String :=
  ["D' 2B' D' 3F D 2B D' 3F' D2",
   "D 2F D' 3B' D 2F' D' 3B",
   "B R' 3D' R 2U R' 3D R 2U' B'",
   "B' 3U' B 2D B' 3U B 2D'",
   "R' 2U R' 3D' R 2U' R' 3D R2",
   "B2 3R' B 2L B' 3R B 2L' B",
   "R' 2D B' 3U' B 2D' B' 3U B R",
   "B 2D B' 3U' B 2D' B' 3U",
   "D R 2B R' 3F' R 2B' R' 3F D'",
   "B 2L B' 3R' B 2L' B' 3R",
   "2R D' 3L' D 2R' D' 3L D",
   "B 3L B 2R' B' 3L' B 2R B2",
   "D2 2B' D' 3F D 2B D' 3F' D'",
   "R' 2B R' 3F' R 2B' R' 3F R2",
   "B' 2R' B' 3L B 2R B' 3L' B2",
   "2F D' 3B' D 2F' D' 3B D",
   "D' R 2B R' 3F' R 2B' R' 3F D",
   "R' 2D B' 3U' B 2D' B' 3U B R",
   "B2 3U' B 2D B' 3U B 2D' B",
   "B' 2U R' 3D' R 2U' R' 3D R B"]

def physical72Templates : List StageTemplate :=
  stageTemplates id #[0, 1, 2, 3, 4, 5] words24to12 split24to12 ++
  stageTemplates (Fin.castAdd 12) #[0, 1, 2, 3, 4, 5] words12to4Left split12to4 ++
  stageTemplates (Fin.natAdd 12) #[0, 1, 2, 3, 4, 5] words12to4Right split12to4

theorem physical72_length : physical72Templates.length = 72 := by decide

theorem physical72_checks :
    physical72Templates.all StageTemplate.check = true ∧
    physical72Templates.all (fun t => checkQuiet t.word) = true ∧
    physical72Templates.all (fun t => t.word.length ≤ 40) = true := by
  decide +native

/-- Each uncorrected stage uses two slice turns at each interior depth. -/
theorem physical72_depthCharges (stage : StageTemplate) (hs : stage ∈ physical72Templates) :
    stage.word.countP (fun t => t.2.1.1 == 1) = 2 ∧
    stage.word.countP (fun t => t.2.1.1 == 2) = 2 := by
  have hc : physical72Templates.all (fun t =>
      (t.word.countP (fun u => u.2.1.1 == 1) = 2) ∧
      (t.word.countP (fun u => u.2.1.1 == 2) = 2)) = true := by
    decide +native
  exact of_decide_eq_true (List.all_eq_true.mp hc stage hs)

private theorem physical72_swaps : physical72Templates.map StageTemplate.swaps =
    split24to12 ++ split12to4.map (liftSwaps (Fin.castAdd 12)) ++
      split12to4.map (liftSwaps (Fin.natAdd 12)) := by decide

private theorem physical72_network :
    colorNetwork (physical72Templates.map StageTemplate.swaps) = permnet72 := by
  have append (a b : List (List (Fin 24 × Fin 24))) :
      colorNetwork (C := Color) (a ++ b) = colorNetwork a ++ colorNetwork b := List.map_append
  rw [physical72_swaps, append, append, colorNetwork_onLeft, colorNetwork_onRight]
  rfl

private theorem physical72_target : permnet72Target = orbitTarget := by
  funext i
  fin_cases i <;> rfl

def certified72 : CertifiedSchedule where
  templates := physical72Templates
  geometry := physical72_checks.1
  quiet := physical72_checks.2.1
  lengths := physical72_checks.2.2
  sorts q hq := by
    rw [physical72_network, ← physical72_target] at *
    exact permnet72_sorts q hq

/-- Every reachable even cube of sufficiently large side length admits a
solution in at most `(36 + ε) * n^2 / lg n` slice turns using permnet72. -/
theorem even_cube_upper_permnet72 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (36 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  have h := certified72.upper ε hε
  simpa [certified72, physical72_length, show (72 : ℝ) / 2 = 36 by norm_num] using h

end Rubik.Cube
