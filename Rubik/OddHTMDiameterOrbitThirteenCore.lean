module

public import Rubik.OddHTMDiameterOrbitGeometry
public import Rubik.OddHTMDiameterOrbitThirteenData
import Mathlib.Tactic

/-! Check corner-fixing words on representatives of the four-edge projections. -/

@[expose] public section

noncomputable section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit.Thirteen

open DiameterJoint (Reply)

abbrev RepresentativeIndex := Fin (32 * representativeCodes.size)

def representativeRecord (i : RepresentativeIndex) : Nat :=
  recordAt representativeCodes 90 i

def representativeImage (i : RepresentativeIndex) (k : Fin 4) : Fin 24 :=
  Fin.ofNat 24 (field (representativeRecord i) 5 k.val)

def representativeReply (i : RepresentativeIndex) : Reply :=
  let code := representativeRecord i
  ⟨field code 5 4, code >>> 25⟩

def checkRepresentative (i : RepresentativeIndex) : Bool :=
  let reply := representativeReply i
  decide (reply.turnCount ≤ 13) &&
    cornerMarks.all (fun k => reply.image k == k) &&
    (List.finRange 4).all fun k => reply.image (pivot k) == edge (representativeImage i k)

def representativeBlock (b : Nat) : List Nat := List.range' (32 * b) 32

def checkRepresentativeBlock (b : Nat) : Bool :=
  (representativeBlock b).all fun k => checkRepresentative (Fin.ofNat _ k)

def routeSymmetry (code : Nat) : Fin 16 := Fin.ofNat 16 code

def routeIndex (code : Nat) : RepresentativeIndex := Fin.ofNat _ (code / 16)

def checkCase (a b code : Nat) : Bool :=
  if lengthOf a + lengthOf b ≤ 13 then true
  else
    let s := routeSymmetry code
    (List.finRange 4).all fun k =>
      representativeImage (routeIndex code) k == target s (projection a b (source s k))

def checkRow (i : LeftIndex) (row : Nat) : Bool :=
  let a := leftRecord i
  (List.finRange 360).all fun j => checkCase a (rightRecord j) (field row 18 j.val)

/-- The checked block containing an index certifies its representative. -/
theorem representative_checked
    (checked : ∀ b : Fin representativeCodes.size, checkRepresentativeBlock b.val = true)
    (i : RepresentativeIndex) : checkRepresentative i = true := by
  let b : Fin representativeCodes.size := ⟨i.val / 32, by have := i.isLt; omega⟩
  have hm : i.val ∈ representativeBlock b.val := by
    rw [representativeBlock, List.mem_range']
    refine ⟨i.val % 32, Nat.mod_lt _ (by decide), ?_⟩
    simpa only [b, Nat.one_mul] using (Nat.div_add_mod i.val 32).symm
  simpa only [Fin.ofNat_val_eq_self] using List.all_eq_true.mp (checked b) i.val hm

/-- A checked row supplies a short pair or a checked word after reorientation. -/
theorem choice_of_row {i : LeftIndex} {j : RightIndex} {row : Nat}
    (hr : checkRow i row = true)
    (checked : ∀ d : RepresentativeIndex, checkRepresentative d = true) :
    lengthOf (leftRecord i) + lengthOf (rightRecord j) ≤ 13 ∨
      ∃ s : Fin 16, ∃ reply : Reply, reply.turnCount ≤ 13 ∧
        (∀ k ∈ cornerMarks, reply.image k = k) ∧
        ∀ k : Fin 4, reply.image (pivot k) =
          edge (target s (projection (leftRecord i) (rightRecord j) (source s k))) := by
  by_cases hshort : lengthOf (leftRecord i) + lengthOf (rightRecord j) ≤ 13
  · exact Or.inl hshort
  have hc := List.all_eq_true.mp hr j (List.mem_finRange j)
  simp only [checkCase, ite_eq_right hshort, List.all_eq_true, beq_iff_eq] at hc
  let d := routeIndex (field row 18 j.val)
  have hd := checked d
  simp only [checkRepresentative, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at hd
  exact Or.inr ⟨_, representativeReply d, hd.1.1, hd.1.2, fun k =>
    (hd.2 k (List.mem_finRange k)).trans (congrArg edge (hc k (List.mem_finRange k)))⟩

end Rubik.Cube.Odd.HTM.DiameterOrbit.Thirteen
