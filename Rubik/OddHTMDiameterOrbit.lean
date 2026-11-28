module

public import Rubik.OddHTMDiameterOrbitData
public import Rubik.OddHTMDiameterJointCheck
import Mathlib.Tactic

/-! Check the first four edge pivots using cached sticker images. A route
selects either two short pair words in a symmetry of the cube or a direct
word for the few projections not covered by those pair words. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit

open DiameterJoint (Reply pairImage)
open WordCertificate

def edges : Vector (Fin 54) 24 := #v[3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 25, 26, 34, 35, 36, 37, 38, 39, 46, 47]

def pivots : Vector (Fin 24) 4 := #v[0, 2, 4, 6]


def edge (i : Fin 24) : Fin 54 := edges[i.val]

def pivot (i : Fin 4) : Fin 54 := edge pivots[i.val]

def field (code width i : Nat) : Nat := (code >>> (width * i)) % (2 ^ width)

def recordAt {n : Nat} (blocks : Vector Nat n) (width : Nat) (i : Fin (32 * n)) : Nat :=
  field (getElem blocks (i.val / 32) (by have := i.isLt; omega)) width (i.val % 32)

abbrev LeftIndex := Fin 528

abbrev RightIndex := Fin 360

def leftRecord (i : LeftIndex) : Nat :=
  recordAt leftCodes 124 ⟨i.val, by have := i.isLt; omega⟩

def rightRecord (i : RightIndex) : Nat :=
  recordAt rightCodes 14 ⟨i.val, by have := i.isLt; omega⟩

def lengthOf (record : Nat) : Nat := record % 16

def leftImage (a : Nat) (i : Fin 24) : Fin 24 := Fin.ofNat 24 (field (a / 16) 5 i.val)

def rightImage (b : Nat) (i : Fin 2) : Fin 24 := Fin.ofNat 24 (field (b / 16) 5 i.val)

/-- Images of the four edge pivots under the product of the pair words. -/
def projection (a b : Nat) (i : Fin 4) : Fin 24 :=
  leftImage a (if i.val < 2 then pivots[i.val] else rightImage b (Fin.ofNat 2 i.val))

def source (s : Fin 16) (i : Fin 4) : Fin 4 :=
  Fin.ofNat 4 (field symmetrySources[s.val] 2 i.val)

def target (s : Fin 16) (i : Fin 24) : Fin 24 :=
  Fin.ofNat 24 (field symmetryTargets[s.val] 5 i.val)

def leftEntries := DiameterPair.levels8.toList.flatten

def rightEntries := DiameterPair.levels10.toList.flatten

theorem leftCount : leftEntries.length = 528 := by decide +kernel

theorem rightCount : rightEntries.length = 360 := by decide +kernel

def leftEntry (i : LeftIndex) : DiameterTail.Entry := leftEntries[i.val]'(leftCount.symm ▸ i.isLt)

def rightEntry (i : RightIndex) : DiameterTail.Entry := rightEntries[i.val]'(rightCount.symm ▸ i.isLt)

theorem leftEntry_mem (i : LeftIndex) : leftEntry i ∈ leftEntries := List.getElem_mem _

theorem rightEntry_mem (i : RightIndex) : rightEntry i ∈ rightEntries := List.getElem_mem _

theorem exists_leftEntry {entry : DiameterTail.Entry} (h : entry ∈ leftEntries) :
    ∃ i : LeftIndex, leftEntry i = entry := by
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem h
  exact ⟨⟨i, leftCount ▸ hi⟩, h⟩

theorem exists_rightEntry {entry : DiameterTail.Entry} (h : entry ∈ rightEntries) :
    ∃ i : RightIndex, rightEntry i = entry := by
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem h
  exact ⟨⟨i, rightCount ▸ hi⟩, h⟩

def rightPivot (i : Fin 2) : Fin 54 := pivot ⟨i.val + 2, by have := i.isLt; omega⟩

def checkLeft (i : LeftIndex) : Bool :=
  let a := leftRecord i
  let entry := leftEntry i
  lengthOf a == entry.turnCount &&
    (List.finRange 24).all (fun j => edge (leftImage a j) == pairImage entry (edge j))

def checkRight (i : RightIndex) : Bool :=
  let b := rightRecord i
  let entry := rightEntry i
  lengthOf b == entry.turnCount &&
    (List.finRange 2).all (fun j => edge (rightImage b j) == pairImage entry (rightPivot j))

/-- Each route records a symmetry and the indices of two pair words. -/
structure Route where
  symmetry : Fin 16
  left : LeftIndex
  right : RightIndex

def decodeRoute (code : Nat) : Route :=
  ⟨Fin.ofNat 16 (code / (528 * 360)), Fin.ofNat 528 code, Fin.ofNat 360 (code / 528)⟩

def checkRoute (a b : Nat) (r : Route) : Bool :=
  let a' := leftRecord r.left
  let b' := rightRecord r.right
  decide (lengthOf a' + lengthOf b' ≤ 17) &&
    (List.finRange 4).all fun i =>
      projection a' b' i == target r.symmetry (projection a b (source r.symmetry i))

def checkReply (a b : Nat) (reply : Reply) : Bool :=
  decide (reply.turnCount ≤ 17) &&
    ([20, 23, 28, 31, 41, 44, 49, 52] : List (Fin 54)).all (fun i => reply.image i == i) &&
    (List.finRange 4).all (fun i => reply.image (pivot i) == edge (projection a b i))

structure Row where
  routes : Nat
  replies : List (Nat × Reply)

def checkCase (a : Nat) (j : RightIndex) (row : Row) : Bool :=
  let b := rightRecord j
  if lengthOf a + lengthOf b ≤ 17 then true
  else
    let code := field row.routes 22 j.val
    if code = 0 then ((row.replies.find? fun r => r.1 == j.val).map Prod.snd).any (checkReply a b)
    else checkRoute a b (decodeRoute (code - 1))

def checkRow (i : LeftIndex) (row : Row) : Bool :=
  let a := leftRecord i
  (List.finRange 360).all fun j => checkCase a j row

end Rubik.Cube.Odd.HTM.DiameterOrbit
