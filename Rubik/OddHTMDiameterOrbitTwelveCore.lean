module

public import Rubik.OddHTMDiameterOrbitThirteenCore
public import Rubik.OddHTMDiameterOrbitTwelveData
import Mathlib.Tactic

/-! Certify either a twelve-turn four-edge projection or one of the listed exceptions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit.Twelve

open DiameterJoint (Reply)

abbrev ExceptionalIndex := Fin 124

def exceptionalImage (d : ExceptionalIndex) (k : Fin 4) : Fin 24 :=
  Fin.ofNat 24 (field exceptionalRecords[d.val] 5 k.val)

def extraIndex (code : Nat) : Fin 5 := Fin.ofNat 5 ((code - 2^18) / 16)

def extraImage (d : Fin 5) (k : Fin 4) : Fin 24 :=
  Fin.ofNat 24 (field extraRecords[d.val] 5 k.val)

def extraReply (d : Fin 5) : Reply :=
  let code := extraRecords[d.val]
  ⟨field code 5 4, code >>> 25⟩

def checkExtra (d : Fin 5) : Bool :=
  let reply := extraReply d
  decide (reply.turnCount ≤ 12) &&
    cornerMarks.all (fun k => reply.image k == k) &&
    (List.finRange 4).all fun k => reply.image (pivot k) == edge (extraImage d k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem extraChecked (i : Fin 5) : checkExtra i = true := by
  fin_cases i <;> decide +kernel

def routeImage (code : Nat) (k : Fin 4) : Fin 24 :=
  if code < 2^18 then Thirteen.representativeImage (Thirteen.routeIndex code) k
  else extraImage (extraIndex code) k

def routeReply (code : Nat) : Reply :=
  if code < 2^18 then Thirteen.representativeReply (Thirteen.routeIndex code)
  else extraReply (extraIndex code)

def exceptionIndex (code : Nat) : ExceptionalIndex := Fin.ofNat 124 (code - 2^19)

def checkCase (a b code : Nat) : Bool :=
  if lengthOf a + lengthOf b ≤ 12 then true
  else if code < 2^19 then
    let s := Thirteen.routeSymmetry code
    decide ((routeReply code).turnCount ≤ 12) &&
      (List.finRange 4).all fun k =>
        routeImage code k == target s (projection a b (source s k))
  else
    (List.finRange 4).all fun k => exceptionalImage (exceptionIndex code) k == projection a b k

def checkRow (i : LeftIndex) (row : Nat) : Bool :=
  let a := leftRecord i
  (List.finRange 360).all fun j => checkCase a (rightRecord j) (field row 20 j.val)

private theorem route_sound (code : Nat)
    (checked : ∀ d : Thirteen.RepresentativeIndex, Thirteen.checkRepresentative d = true) :
    (∀ k ∈ cornerMarks, (routeReply code).image k = k) ∧
    ∀ k : Fin 4, (routeReply code).image (pivot k) = edge (routeImage code k) := by
  by_cases h : code < 2^18
  · have hw := checked (Thirteen.routeIndex code)
    simp only [Thirteen.checkRepresentative, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hw
    simpa only [routeReply, routeImage, if_pos h] using
      And.intro hw.1.2 (fun k => hw.2 k (List.mem_finRange k))
  · have hw := extraChecked (extraIndex code)
    simp only [checkExtra, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hw
    simpa only [routeReply, routeImage, if_neg h] using
      And.intro hw.1.2 (fun k => hw.2 k (List.mem_finRange k))

/-- A checked row supplies a short pair, a short word after reorientation, or an exception. -/
theorem choice_of_row {i : LeftIndex} {j : RightIndex} {row : Nat}
    (hr : checkRow i row = true)
    (checked : ∀ d : Thirteen.RepresentativeIndex, Thirteen.checkRepresentative d = true) :
    lengthOf (leftRecord i) + lengthOf (rightRecord j) ≤ 12 ∨
      (∃ s : Fin 16, ∃ reply : Reply, reply.turnCount ≤ 12 ∧
        (∀ k ∈ cornerMarks, reply.image k = k) ∧
        ∀ k : Fin 4, reply.image (pivot k) =
          edge (target s (projection (leftRecord i) (rightRecord j) (source s k))) ) ∨
      ∃ d : ExceptionalIndex, ∀ k : Fin 4,
        exceptionalImage d k = projection (leftRecord i) (rightRecord j) k := by
  by_cases hshort : lengthOf (leftRecord i) + lengthOf (rightRecord j) ≤ 12
  · exact Or.inl hshort
  let code := field row 20 j.val
  have hc : checkCase (leftRecord i) (rightRecord j) code = true :=
    List.all_eq_true.mp hr j (List.mem_finRange j)
  have hc := hc
  simp only [checkCase, if_neg hshort] at hc
  by_cases hroute : code < 2^19
  · simp only [if_pos hroute, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, beq_iff_eq] at hc
    obtain ⟨hcorner, hproj⟩ := route_sound code checked
    exact Or.inr (Or.inl ⟨_, _, hc.1, hcorner, fun k =>
      (hproj k).trans (congrArg edge (hc.2 k (List.mem_finRange k)))⟩)
  · simp only [if_neg hroute, List.all_eq_true, beq_iff_eq] at hc
    exact Or.inr (Or.inr ⟨_, fun k => hc k (List.mem_finRange k)⟩)

end Rubik.Cube.Odd.HTM.DiameterOrbit.Twelve
