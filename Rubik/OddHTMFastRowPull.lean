module

public import Rubik.OddHTMRowBitmap
public import Rubik.OddHTMVectorRank
import Mathlib.Tactic

/-! Build pull tables using the vector codec. All lookup tables retain
their specifications in terms of left multiplication in phase two. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CosetBitmap

theorem permutationImages8_apply (i : Fin 40320) :
    permutationImages8[i.val] = Vector.ofFn fun j => (((permIndex 8).symm i) j).val := by
  simpa only [permutationImages8, Vector.getElem_ofFn, Fin.eta] using unrankImages_correct 8 i

theorem rankComposedImages_perm (p q : Equiv.Perm (Fin 8)) :
    rankComposedImages (Vector.ofFn fun j => (p j).val) (Vector.ofFn fun j => (q j).val) =
      ((permIndex 8) (p * q)).val := by
  have himages :
      (Vector.ofFn fun j : Fin 8 =>
        (Vector.ofFn fun k : Fin 8 => (p k).val)[(Vector.ofFn fun k : Fin 8 => (q k).val)[j.val]]!) =
      Vector.ofFn (fun j => ((p * q) j).val) := by
    refine congrArg (fun f : Fin 8 → Nat => Vector.ofFn f) (funext fun j => ?_)
    simp only [Vector.getElem_ofFn, Fin.eta]
    rw [getElem!_pos (Vector.ofFn fun k : Fin 8 => (p k).val) _ (q j).isLt, Vector.getElem_ofFn]
    rfl
  rw [rankComposedImages, himages, rankImages_perm]

theorem movedRank8_perm (p : Equiv.Perm (Fin 8)) (i : Fin 40320) :
    movedRank8 (Vector.ofFn fun j => (p j).val) i =
      ((permIndex 8) (p * (permIndex 8).symm i)).val := by
  rw [movedRank8, permutationImages8_apply i, rankComposedImages_perm]

theorem movedRank8_congr {A : Type} (e : A ≃ Fin 8) (p : Equiv.Perm A) (i : Fin 40320) :
    movedRank8 (Vector.ofFn fun j => (e.permCongr p j).val) i =
      ((e.permCongr.trans (permIndex 8)) (p * (e.permCongr.trans (permIndex 8)).symm i)).val := by
  rw [movedRank8_perm]
  change _ = ((permIndex 8) (e.permCongr (p * e.permCongr.symm ((permIndex 8).symm i)))).val
  rw [Equiv.permCongr_mul, Equiv.apply_symm_apply]

def fastRowPull (a : preservedPhase) : RowPull :=
  let undo := a⁻¹
  let c := Vector.ofFn fun i => (phaseCornerIndex.permCongr (markedPermutation undo 3 .y) i).val
  let e := Vector.ofFn fun i => (phaseEdgeIndex.permCongr (markedPermutation undo 2 .y) i).val
  let middle := Vector.ofFn (denseMiddleStep undo)
  ⟨buildRankArray c 40320, buildRankArray e 1,
    Vector.ofFn fun m : Fin 4096 => permuteRow (fun i => middle[i.val]) m.val⟩

theorem fastRowPull_eq (a : preservedPhase) : fastRowPull a = rowPull a := by
  rw [rowPull_formula]
  simp only [fastRowPull, buildRankArray, movedRank8_congr, Nat.mul_one, Vector.getElem_ofFn, Fin.eta,
    denseCornerStep, denseEdgeStep, cornerRankEquiv, edgeRankEquiv]
  rfl

def fastPhaseTwoRowPulls : List RowPull :=
  phaseTwoMoves.attach.map fun t => fastRowPull (phaseTwoTurn t.val t.property)

theorem fastPhaseTwoRowPulls_eq : fastPhaseTwoRowPulls = phaseTwoRowPulls := by
  simp only [fastPhaseTwoRowPulls, phaseTwoRowPulls, fastRowPull_eq]

end Rubik.Cube.Odd.HTM.CosetBitmap
