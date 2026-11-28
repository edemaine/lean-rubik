module

public import Rubik.OddHTMDiameterOrbit
public import Rubik.OddHTMDiameterTripleData
public import Rubik.OddHTMDiameterEndgameRaw
import Mathlib.Tactic

/-! Check the remaining seven edge pivots after four edge cubies are solved.
The cached permutations act on the sixteen stickers of the other edges. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.DiameterEndgame

open DiameterOrbit (field)
open DiameterJoint (Reply pairImage)

def edge (i : Fin 16) : Fin 54 := edgeIndices[i.val]

def active (i : Fin 7) : Fin 16 := activeIndices[i.val]

def image (code : Nat) (i : Fin 16) : Fin 16 :=
  Fin.ofNat 16 (field (code / 32) 4 i.val)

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

def fixedIndices : List (Fin 54) := [20, 23, 28, 31, 41, 44, 49, 52, 3, 5, 8, 10]

def checkDirectRecords (frontCode tailCode : Nat) (reply : Reply) : Bool :=
  decide (reply.turnCount ≤ 20) &&
    fixedIndices.all (fun k => reply.image k == k) &&
    (List.finRange 7).all (fun k =>
      reply.image (edge (combined frontCode tailCode (active k))) == edge (active k))

def checkDirect (i : FrontIndex) (j : TailIndex) (reply : Reply) : Bool :=
  checkDirectRecords (frontRecord i) (tailRecord j) reply

def directReply (i : DirectIndex) : Reply :=
  let r := directRecord i
  ⟨(r >>> 22) % 32, r >>> 27⟩

def checkStored (i : DirectIndex) : Bool := checkDirect (directFront i) (directTail i) (directReply i)

def directBlockIndex (i : Fin 193) (j : Fin 32) : DirectIndex :=
  ⟨32 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

def checkDirectBlock (i : Fin 193) : Bool :=
  (List.finRange 32).all fun j => checkStored (directBlockIndex i j)

def frontBlockIndex (i : Fin 84) (j : Fin 32) : FrontIndex :=
  ⟨32 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

def checkFrontBlock (i : Fin 84) : Bool :=
  (List.finRange 32).all fun j => checkFront (frontBlockIndex i j)

end Rubik.Cube.Odd.HTM.DiameterEndgame
