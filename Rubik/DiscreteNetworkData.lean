module

public import Rubik.FullCenterBatch
public meta import Rubik.FullCenterBatch
public meta import Rubik.DiagonalCycleData
public meta import Rubik.Physical61Data
import Mathlib.Tactic

/-! The 65-stage brobdicube schedule used by the larger rows of Table C.1.
The words are from the paper's supplementary data at revision 41343d6. -/

@[expose] public section

namespace Rubik.Cube.DiscreteNetwork

open Network

def split24Words : List String := [
  "L 2F L' 3D' L 2F' L' 3D",
  "D 2B2 D' 3F D 2B2 D' 3F'",
  "3L U 2R U' 3L' U 2R' U'",
  "3F U2 2R U2 3F' U2 2R' U2",
  "3L' F 2R F' 3L F 2R' F'",
  "R 2U' R' 3B R 2U R' 3B'",
  "F 2L F' 3R F 2L' F' 3R'",
  "B2 2D' B2 3R' B2 2D B2 3R",
  "D 2F D' 3B' D 2F' D' 3B",
  "B' 2L B2 3D' B2 2L' B2 3D B2 B",
  "B 3B D2 2R' D2 3B' D2 2R D2 B'",
  "F' D' 2R' B2 3U' B2 2R B2 3U B2 D F",
  "F' R' U' U2 3B U2 2L U2 3B' U2 2L' U R F",
  "F2 R2 2D R2 3F R2 2D' R2 3F' F2",
  "L D2 R2 3D R2 2B R2 3D' R2 2B' D2 L'",
  "3R' D2 2F' D2 3R D2 2F D2",
  "D L 2B' L2 3U L2 2B L2 3U' L2 L' D'",
  "R' L2 3B' L2 2D' L2 3B L2 2D R",
  "F L' D' 2R D2 3B' D2 2R' D2 3B D2 D L F'",
  "U R D2 2L B2 3D' B2 2L' B2 3D B2 D2 R' U'",
  "F U R 2B U2 3R U2 2B' U2 3R' U2 R' U' F'",
  "R F' 3F D2 2L D2 3F' D2 2L' D2 F R'",
  "L2 B2 2L' D2 3F D2 2L D2 3F' D2 B2 L2",
  "L U2 F' D' R2 3D R2 2B R2 3D' R2 2B' D F U2 L'",
  "L2 3B L2 2D L2 3B' L2 2D'",
  "R' B2 L 2F L2 3D L2 2F' L2 3D' L2 L' B2 R"
]

def split16Words : List String := [
  "2R2 F' 3D' F 2R2 F' 3D F",
  "2R2 B' 3U' B 2R2 B' 3U B",
  "B 2U2 B' 3D B 2U2 B' 3D'",
  "R 2D R' 3U2 R 2D' R' 3U2",
  "L' 3U2 L 2D L' 3U2 L 2D'",
  "R' 3U R 2D' R' 3U' R 2D",
  "2U' R' 3D R 2U R' 3D' R",
  "2U' L' 3D L 2U L' 3D' L",
  "R 3D R 2U2 R' 3D' R 2U2 R' R'",
  "B' R 2D' R' 3U R 2D R' 3U' B",
  "2D B' 3U B 2D' B' 3U' B",
  "R' L2 3D L2 2F2 L2 3D' L2 2F2 R",
  "R' B2 2U B2 3L2 B2 2U' B2 3L2 R",
  "B R2 3B2 R2 2U R2 3B2 R2 2U' B'",
  "F F 2D' F' 3U F 2D F' 3U' F'",
  "F' L F2 3L2 F2 2D F2 3L2 F2 2D' L' F",
  "L' 3D' B 2U B' 3D B 2U' B' L",
  "R2 3D R 2U2 R' 3D' R 2U2 R' R2"
]

def split8Words : List String := [
  "3B2 L 2F2 L' 3B2 L 2F2 L'",
  "2F2 L' 3B2 L 2F2 L' 3B2 L",
  "2B2 L' 3F2 L 2B2 L' 3F2 L",
  "3F2 L 2B2 L' 3F2 L 2B2 L'",
  "2D F' B' 3U F B 2D2 F' B' 3U' F B 2D",
  "2D2 R' 3U2 R 2D2 R' 3U2 R",
  "3U2 R 2D2 R' 3U2 R 2D2 R'"
]

def wireOrder : Equiv.Perm (Fin 24) where
  toFun := ![0,1,2,3,20,21,22,23,4,5,6,7,12,13,14,15,8,9,10,11,16,17,18,19]
  invFun := ![0,1,2,3,8,9,10,11,16,17,18,19,12,13,14,15,20,21,22,23,4,5,6,7]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Read off a word's action on its designated reference wires. -/
def induced {n : ℕ} (emb : Fin n → Fin 24) (w : List (Move 2)) (i : Fin n) : Fin n :=
  let target := (eval permutation w (speffz 1 2 (emb i))).val
  ((List.finRange n).find? fun j => (speffz (m := 2) 1 2 (emb j)).val == target).getD i

/-- Factoring into swaps is followed by a separate check against the
reference sticker permutations. -/
def swapsOf {n : ℕ} (f : Fin n → Fin n) : List (Fin n × Fin n) := Id.run do
  let mut current := fun i : Fin n => i
  let mut swaps := []
  for i in List.finRange n do
    let a := current i
    let b := f i
    if a ≠ b then
      swaps := (a,b) :: swaps
      current := (Equiv.swap a b) ∘ current
  return swaps.reverse

def oriented (faces : Array ℕ) (ws : List String) : List (List (Move 2)) :=
  ws.map fun s => ((parseReferenceWord s).getD []).map (reorient faces)

def wireSwaps {n : ℕ} (emb : Fin n → Fin 24) (ws : List (List (Move 2))) :
    List (List (Fin n × Fin n)) := ws.map (fun w => swapsOf (induced emb w))

def leftWords := oriented #[2,5,3,0,1,4] split8Words.reverse
def middleWords := oriented #[0,1,2,3,4,5] split8Words.reverse
def rightWords := oriented #[0,2,3,4,1,5] split8Words.reverse
def firstWords := oriented #[0,1,2,3,4,5] split24Words.reverse
def restWords := oriented #[0,1,2,3,4,5] split16Words.reverse

def leftEmb (i : Fin 8) := wireOrder (i.castAdd 16)
def middleEmb (i : Fin 8) := wireOrder ((i.castAdd 8).natAdd 8)
def rightEmb (i : Fin 8) := wireOrder ((i.natAdd 8).natAdd 8)
def restEmb (i : Fin 16) := wireOrder (i.natAdd 8)

def firstSwaps := wireSwaps wireOrder firstWords
def restSwaps := wireSwaps restEmb restWords
def leftSwaps := wireSwaps leftEmb leftWords
def middleSwaps := wireSwaps middleEmb middleWords
def rightSwaps := wireSwaps rightEmb rightWords


def target : Fin 24 → Color :=
  Fin.addCases (motive := fun _ => Color) (pairTarget 0 5) (Fin.addCases (motive := fun _ => Color) (pairTarget 1 3) (pairTarget 2 4))

theorem ordered_target : orbitTarget ∘ wireOrder = target := by
  funext i
  fin_cases i <;> rfl

/-- The network processes the outer pair first, then splits and solves the
four remaining faces. -/
def tailSwaps : List (List (Fin 16 × Fin 16)) :=
  restSwaps ++ middleSwaps.map (liftSwaps (Fin.castAdd 8)) ++ rightSwaps.map (liftSwaps (Fin.natAdd 8))

def logicalSwaps : List (List (Fin 24 × Fin 24)) :=
  firstSwaps ++ leftSwaps.map (liftSwaps (Fin.castAdd 16)) ++ tailSwaps.map (liftSwaps (Fin.natAdd 8))

def templates : List StageTemplate :=
  ((firstWords ++ leftWords ++ restWords ++ middleWords ++ rightWords).zip
    (logicalSwaps.map (liftSwaps wireOrder))).map fun (w,s) => ⟨some w, s⟩

theorem templates_swaps : templates.map StageTemplate.swaps = logicalSwaps.map (liftSwaps wireOrder) := by
  decide +native

theorem split_first :
    ∀ x : BitVec 24, x.cpop.toNat = 8 → CanSolve (bitNetwork firstSwaps) (255 : BitVec 24) x :=
  checkBinary_correct _ _ _ (by decide +native)

theorem split_rest :
    ∀ x : BitVec 16, x.cpop.toNat = 8 → CanSolve (bitNetwork restSwaps) (255 : BitVec 16) x :=
  checkBinary_correct _ _ _ (by decide +native)

theorem split_pairs :
    checkBinary leftSwaps (15 : BitVec 8) 4 = true ∧
      checkBinary middleSwaps (15 : BitVec 8) 4 = true ∧
      checkBinary rightSwaps (15 : BitVec 8) 4 = true := by
  decide +native

theorem geometry :
    templates.all (fun t => checkFullBatch t.word (wirePermutation t.swaps)) = true := by
  decide +native

end Rubik.Cube.DiscreteNetwork
