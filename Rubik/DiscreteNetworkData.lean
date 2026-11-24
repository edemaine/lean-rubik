module

public import Rubik.FullCenterBatch
public meta import Rubik.FullCenterBatch
public meta import Rubik.DiagonalCycleData
public meta import Rubik.Physical61Data
import Rubik.NetworkBitmap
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

/- Move codes transcribed from the supplementary words above. -/
def split24TurnWords : List (List (Move 2)) := [
  unpackReferenceWord 8 0x465b01d65201,
  unpackReferenceWord 8 0xca97053a9705,
  unpackReferenceWord 8 0x92d03190900d,
  unpackReferenceWord 8 0x4ad4b248948e,
  unpackReferenceWord 8 0x9ad08d9890b1,
  unpackReferenceWord 8 0xd27183427a83,
  unpackReferenceWord 8 0xce6ac23e61c2,
  unpackReferenceWord 8 0x3d62d6cd6bd6,
  unpackReferenceWord 8 0x429b05d29205,
  unpackReferenceWord 10 0x116456ad6d561e8,
  unpackReferenceWord 10 0xa17257d17b57404,
  unpackReferenceWord 12 0x8558c5895b05ada66,
  unpackReferenceWord 14 0x8302b4b44874904a49e6,
  unpackReferenceWord 10 0x53256f54e54b554,
  unpackReferenceWord 12 0x957b95d552954555c1,
  unpackReferenceWord 8 0x5c85cf5ec5f3,
  unpackReferenceWord 12 0xa654f04ca4cc4ee045,
  unpackReferenceWord 10 0xcb4d04ef4f44e7,
  unpackReferenceWord 14 0x981157417b57d17269942,
  unpackReferenceWord 14 0x9275d6456ad6d561d70c0,
  unpackReferenceWord 14 0x9a49d2cd2b923d2283002,
  unpackReferenceWord 12 0x9c25eb5f25c75ce983,
  unpackReferenceWord 12 0x4d65f25c75ce5eb593,
  unpackReferenceWord 16 0x952085b95d55295455a66481,
  unpackReferenceWord 8 0xbd3d132d3413,
  unpackReferenceWord 14 0xd6953d53b134532015a7
]

def split16TurnWords : List (List (Move 2)) := [
  unpackReferenceWord 8 0x9199b0b599b,
  unpackReferenceWord 8 0x10ca1b130a1b,
  unpackReferenceWord 8 0xd68604468604,
  unpackReferenceWord 8 0x7a7bc37a72c3,
  unpackReferenceWord 8 0xbc17a52c17a5,
  unpackReferenceWord 8 0x2c3c27bc3327,
  unpackReferenceWord 8 0xf59c60d19ea,
  unpackReferenceWord 8 0x7594605196a,
  unpackReferenceWord 10 0x9e7603d67603443,
  unpackReferenceWord 10 0x1309cb0cc9ef0e8,
  unpackReferenceWord 8 0x130a2f10ca0b,
  unpackReferenceWord 10 0xda4f54da4d14e7,
  unpackReferenceWord 10 0xdf5aa59f5865a7,
  unpackReferenceWord 10 0xa2a562546562544,
  unpackReferenceWord 10 0x9b098b08c9af082,
  unpackReferenceWord 12 0xa5bd47d42d47d4066,
  unpackReferenceWord 10 0x68a84468184d65,
  unpackReferenceWord 10 0x567603d67603455
]

def split8TurnWords : List (List (Move 2)) := [
  unpackReferenceWord 8 0x95a06295a062,
  unpackReferenceWord 8 0x6295a06295a,
  unpackReferenceWord 8 0x6095c06095c,
  unpackReferenceWord 8 0x95c06095c060,
  unpackReferenceWord 13 0xb102c2899d10232898b,
  unpackReferenceWord 8 0xde9dd0de9dd,
  unpackReferenceWord 8 0x9dd0de9dd0de
]

def leftWords := split8TurnWords.reverse.map (List.map (reorient #[2,5,3,0,1,4]))
def middleWords := split8TurnWords.reverse
def rightWords := split8TurnWords.reverse.map (List.map (reorient #[0,2,3,4,1,5]))
def firstWords := split24TurnWords.reverse
def restWords := split16TurnWords.reverse

def leftEmb (i : Fin 8) := wireOrder (i.castAdd 16)
def middleEmb (i : Fin 8) := wireOrder ((i.castAdd 8).natAdd 8)
def rightEmb (i : Fin 8) := wireOrder ((i.natAdd 8).natAdd 8)
def restEmb (i : Fin 16) := wireOrder (i.natAdd 8)

/- The swaps are recorded in execution order and checked against the physical words below. -/

def firstSwaps : List (List (Fin 24 × Fin 24)) := [
  [(2, 12), (4, 8), (4, 21), (2, 19)],
  [(1, 10), (7, 14), (1, 22), (7, 18)],
  [(2, 23), (7, 16), (10, 2), (13, 7)],
  [(3, 8), (7, 12), (3, 19), (7, 23)],
  [(3, 21), (5, 16), (10, 3), (15, 5)],
  [(3, 17), (6, 20), (11, 6), (12, 3)],
  [(2, 19), (5, 21), (11, 5), (14, 2)],
  [(1, 9), (6, 14), (1, 16), (6, 23)],
  [(1, 15), (7, 10), (7, 18), (1, 22)],
  [(0, 13), (5, 10), (5, 17), (0, 21)],
  [(2, 15), (6, 9), (6, 18), (2, 20)],
  [(0, 23), (4, 19), (10, 0), (13, 4)],
  [(3, 16), (5, 22), (10, 5), (12, 3)],
  [(0, 21), (7, 16), (8, 7), (15, 0)],
  [(1, 18), (6, 23), (9, 1), (13, 6)],
  [(1, 22), (7, 17), (8, 7), (14, 1)],
  [(3, 19), (7, 22), (11, 7), (15, 3)],
  [(7, 14), (7, 15)],
  [(2, 14), (6, 10), (6, 20), (2, 18)],
  [(3, 18), (6, 3)],
  [(1, 20), (8, 1)],
  [(4, 16), (5, 4)],
  [(3, 17), (5, 23), (10, 3), (12, 5)],
  [(0, 17), (0, 22)],
  [(0, 5), (0, 12)],
  [(2, 15), (2, 23)]
]

def restSwaps : List (List (Fin 16 × Fin 16)) := [
  [(0, 11), (5, 0)],
  [(0, 15), (1, 0)],
  [(1, 6), (11, 14)],
  [(5, 6), (5, 8)],
  [(0, 4), (8, 15)],
  [(0, 5), (8, 14)],
  [(1, 4), (11, 15)],
  [(1, 6), (1, 14)],
  [(5, 14), (5, 15)],
  [(0, 11), (6, 0)],
  [(0, 15), (12, 0)],
  [(4, 11), (8, 4)],
  [(6, 14), (13, 6)],
  [(2, 14), (5, 2)],
  [(1, 10), (5, 1)],
  [(7, 8), (7, 15)],
  [(1, 15), (9, 1)],
  [(3, 9), (3, 15)]
]

def leftSwaps : List (List (Fin 8 × Fin 8)) := [
  [(3, 6), (5, 3)],
  [(0, 5), (0, 6)],
  [(0, 6), (3, 5)],
  [(2, 6), (3, 2)],
  [(2, 3), (2, 7)],
  [(0, 1), (0, 5)],
  [(0, 4), (1, 0)]
]

def middleSwaps : List (List (Fin 8 × Fin 8)) := [
  [(1, 5), (2, 1)],
  [(1, 2), (1, 6)],
  [(1, 5), (2, 6)],
  [(2, 5), (4, 2)],
  [(3, 4), (3, 5)],
  [(1, 6), (1, 7)],
  [(0, 7), (6, 0)]
]

def rightSwaps : List (List (Fin 8 × Fin 8)) := [
  [(1, 5), (2, 1)],
  [(1, 2), (1, 6)],
  [(1, 5), (2, 6)],
  [(2, 5), (4, 2)],
  [(3, 4), (3, 5)],
  [(1, 6), (1, 7)],
  [(0, 7), (6, 0)]
]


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
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem split_first :
    ∀ x : BitVec 24, x.cpop.toNat = 8 → CanSolve (bitNetwork firstSwaps) (255 : BitVec 24) x := by
  intro x hx
  apply canSolve_of_bitmap_eq ?_ hx
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem split_rest :
    ∀ x : BitVec 16, x.cpop.toNat = 8 → CanSolve (bitNetwork restSwaps) (255 : BitVec 16) x := by
  intro x hx
  apply canSolve_of_bitmap_eq ?_ hx
  decide +kernel

private theorem checkBinary_of_routes {n : Nat} {stages : List (List (Fin n × Fin n))}
    {target : BitVec n} {weight : Nat}
    (h : ∀ x : BitVec n, x.cpop.toNat = weight → CanSolve (bitNetwork stages) target x) :
    checkBinary stages target weight = true := by
  apply List.all_eq_true.mpr
  intro i _
  let x := BitVec.ofNat n i
  change (x.cpop.toNat != weight || (coverage (bitNetwork stages) target).contains x) = true
  by_cases hw : x.cpop.toNat = weight
  · have hm := Std.HashSet.contains_iff_mem.mpr ((mem_coverage _ _ _).mpr (h x hw))
    rw [hm, Bool.or_true]
  · simp [hw]

theorem split_pairs :
    checkBinary leftSwaps (15 : BitVec 8) 4 = true ∧
      checkBinary middleSwaps (15 : BitVec 8) 4 = true ∧
      checkBinary rightSwaps (15 : BitVec 8) 4 = true := by
  refine ⟨checkBinary_of_routes ?_, checkBinary_of_routes ?_, checkBinary_of_routes ?_⟩ <;>
    intro x hx <;> apply canSolve_of_bitmap_eq ?_ hx <;> decide +kernel

private def checkStage (stage : StageTemplate) : Bool :=
  checkFullBatch stage.word (wirePermutation stage.swaps)

/- Check the recorded actions in small groups to bound kernel memory usage. -/
section

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem geometryBlock0 :
    ((templates.drop 0).take 8).all checkStage = true := by
  decide +kernel

private theorem geometryBlock8 :
    ((templates.drop 8).take 8).all checkStage = true := by
  decide +kernel

private theorem geometryBlock16 :
    ((templates.drop 16).take 8).all checkStage = true := by
  decide +kernel

private theorem geometryBlock24 :
    ((templates.drop 24).take 8).all checkStage = true := by
  decide +kernel

private theorem geometryBlock32 :
    ((templates.drop 32).take 8).all checkStage = true := by
  decide +kernel

private theorem geometryBlock40 :
    ((templates.drop 40).take 8).all checkStage = true := by
  decide +kernel

private theorem geometryBlock48 :
    ((templates.drop 48).take 8).all checkStage = true := by
  decide +kernel

private theorem geometryBlock56 :
    ((templates.drop 56).take 8).all checkStage = true := by
  decide +kernel

private theorem geometryBlock64 : (templates.drop 64).all checkStage = true := by
  decide +kernel

end

private theorem checkGeometryBlock (offset : Nat)
    (hfirst : ((templates.drop offset).take 8).all checkStage = true)
    (hrest : (templates.drop (offset + 8)).all checkStage = true) :
    (templates.drop offset).all checkStage = true := by
  calc
    (templates.drop offset).all checkStage =
        (((templates.drop offset).take 8) ++ ((templates.drop offset).drop 8)).all checkStage :=
      congrArg (fun stages => stages.all checkStage) (List.take_append_drop 8 (templates.drop offset)).symm
    _ = true := by simp only [List.all_append, hfirst, List.drop_drop, hrest, Bool.true_and]

theorem geometry :
    templates.all (fun t => checkFullBatch t.word (wirePermutation t.swaps)) = true := by
  change (templates.drop 0).all checkStage = true
  exact checkGeometryBlock 0 geometryBlock0 <|
    checkGeometryBlock 8 geometryBlock8 <|
    checkGeometryBlock 16 geometryBlock16 <|
    checkGeometryBlock 24 geometryBlock24 <|
    checkGeometryBlock 32 geometryBlock32 <|
    checkGeometryBlock 40 geometryBlock40 <|
    checkGeometryBlock 48 geometryBlock48 <|
    checkGeometryBlock 56 geometryBlock56 geometryBlock64

end Rubik.Cube.DiscreteNetwork
