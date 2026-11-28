module

public import Rubik.OddHTMDiameterOrbit
public import Rubik.OddHTMDiameterTripleData
public import Rubik.OddHTMDiameterEndgameData
import Mathlib.Tactic

/-! Check the remaining seven edge pivots after four edge cubies are solved.
The cached permutations act on the sixteen stickers of the other edges. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.DiameterEndgame

open DiameterOrbit (field recordAt)
open DiameterJoint (Reply pairImage)

abbrev FrontIndex := Fin 2688

abbrev TailIndex := Fin 960

def edge (i : Fin 16) : Fin 54 := edgeIndices[i.val]

def active (i : Fin 7) : Fin 16 := activeIndices[i.val]

def lengthOf (code : Nat) : Nat := code % 32

def image (code : Nat) (i : Fin 16) : Fin 16 :=
  Fin.ofNat 16 (field (code / 32) 4 i.val)

def frontRecord (i : FrontIndex) : Nat := recordAt frontCodes 69 i

def tailRecord (j : TailIndex) : Nat := recordAt tailCodes 69 j

def forward (s : Fin 16) (i : Fin 16) : Fin 16 :=
  Fin.ofNat 16 (field forwardCodes[s.val] 4 i.val)

def backward (s : Fin 16) (i : Fin 16) : Fin 16 :=
  Fin.ofNat 16 (field inverseCodes[s.val] 4 i.val)

theorem frontWidth (i : Fin 84) : DiameterTriple.levels12[i.val].length = 32 := by
  fin_cases i <;> decide +kernel

theorem tailWidth (i : Fin 30) : DiameterTail.batches[i.val].length = 32 := by
  fin_cases i <;> decide +kernel

def batchEntry {n : Nat} (batches : Vector (List DiameterTail.Entry) n)
    (width : ∀ i : Fin n, batches[i.val].length = 32) (k : Fin (32 * n)) : DiameterTail.Entry :=
  let i : Fin n := ⟨k.val / 32, by have := k.isLt; omega⟩
  getElem batches[i.val] (k.val % 32) (by rw [width i]; omega)

def frontEntry (i : FrontIndex) : DiameterTail.Entry :=
  batchEntry DiameterTriple.levels12 frontWidth i

def tailEntry (j : TailIndex) : DiameterTail.Entry :=
  batchEntry DiameterTail.batches tailWidth j

def checkEntry (record : Nat) (entry : DiameterTail.Entry) : Bool :=
  lengthOf record == entry.turnCount &&
    (List.finRange 16).all (fun i => edge (image record i) == pairImage entry (edge i))

def checkFront (i : FrontIndex) : Bool := checkEntry (frontRecord i) (frontEntry i)

def checkTail (j : TailIndex) : Bool := checkEntry (tailRecord j) (tailEntry j)

def combined (a b : Nat) (i : Fin 16) : Fin 16 :=
  image a (image b i)

def fits (i : FrontIndex) (j : TailIndex) : Bool :=
  let a := lengthOf (frontRecord i)
  decide (a + lengthOf (tailRecord j) ≤ 24) ||
    (j == difficultIndex && decide (10 < a))

structure Route where
  symmetry : Fin 16
  front : FrontIndex
  tail : TailIndex

def decodeRoute (code : Nat) : Route :=
  ⟨Fin.ofNat 16 code, Fin.ofNat 2688 (code / 16), Fin.ofNat 960 (code / (16 * 2688))⟩

def checkRoute (i : FrontIndex) (j : TailIndex) (route : Route) : Bool :=
  let a := frontRecord i
  let b := tailRecord j
  let c := frontRecord route.front
  let d := tailRecord route.tail
  let s := route.symmetry
  fits route.front route.tail &&
    (List.finRange 7).all fun k =>
      combined c d (active k) == forward s (combined a b (backward s (active k)))

def fixedIndices : List (Fin 54) := [20, 23, 28, 31, 41, 44, 49, 52, 3, 5, 8, 10]

def checkDirect (i : FrontIndex) (j : TailIndex) (reply : Reply) : Bool :=
  decide (reply.turnCount ≤ 24) &&
    fixedIndices.all (fun k => reply.image k == k) &&
    (List.finRange 7).all (fun k =>
      reply.image (edge (combined (frontRecord i) (tailRecord j) (active k))) == edge (active k))

def directWords : Vector Reply 5 := #v[
  ⟨18, 0x532d8f325a723490391aa⟩,
  ⟨18, 0xc8a1d10280701daa040e1⟩,
  ⟨18, 0x65bd0b03410040ed02a01⟩,
  ⟨18, 0x65b8c90400d0355001da1⟩,
  ⟨18, 0xc8a58f01c0a02a0703541⟩
]

def directStart : Nat := 1 + 16 * 2688 * 960

def directWord (code : Nat) : Reply :=
  directWords[(Fin.ofNat 5 (code - directStart)).val]

/-- A positive route field either reorients the position or selects a direct word.
Zero uses a solution already present in the two endgame tables. -/
def checkCase (i : FrontIndex) (j : TailIndex) (code : Nat) : Bool :=
  if code = 0 then fits i j
  else if code < directStart then checkRoute i j (decodeRoute (code - 1))
  else checkDirect i j (directWord code)

def expensiveTails (frontLength : Nat) : List TailIndex :=
  if frontLength ≤ 8 then []
  else if frontLength ≤ 10 then tails16
  else if frontLength = 11 then tails14
  else tails13

def checkRow (i : FrontIndex) (row : Nat) : Bool :=
  (expensiveTails (lengthOf (frontRecord i))).zipIdx.all fun (j, k) =>
    checkCase i j (field row 26 k)

end Rubik.Cube.Odd.HTM.DiameterEndgame
