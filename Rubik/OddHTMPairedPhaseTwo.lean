module

public import Rubik.OddHTMDenseTransitions
public meta import Rubik.OddHTMDenseTransitions
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-! Use all 24 middle-edge permutations as one bitmap row. The last two
up/down edges can exchange places, with their order forced by the parity
of the other components. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace PairedPhaseTwo

def swapLastEdges : Equiv.Perm (Fin 8) := Equiv.swap 6 7

def edgePairRank (p : Equiv.Perm (Fin 8)) : Fin 20160 :=
  ⟨((permIndex 8) p).val / 2, by
    have h : ((permIndex 8) p).val < 40320 := ((permIndex 8) p).isLt
    omega⟩

private def adjacentRanksCheck : Bool :=
  (List.finRange 40320).all fun r =>
    ((permIndex 8) ((permIndex 8).symm r * swapLastEdges)).val ==
      2 * (r.val / 2) + (1 - r.val % 2)

set_option maxRecDepth 8192 in
private theorem adjacentRanksCheck_true : adjacentRanksCheck = true := by
  decide +native

theorem swapLastEdges_rank (p : Equiv.Perm (Fin 8)) :
    ((permIndex 8) (p * swapLastEdges)).val =
      2 * (((permIndex 8) p).val / 2) + (1 - ((permIndex 8) p).val % 2) := by
  let r := (permIndex 8) p
  have h := beq_iff_eq.mp (List.all_eq_true.mp adjacentRanksCheck_true r (List.mem_finRange r))
  simpa only [r, Equiv.symm_apply_apply] using h

@[simp] theorem edgePairRank_swap (p : Equiv.Perm (Fin 8)) :
    edgePairRank (p * swapLastEdges) = edgePairRank p := by
  apply Fin.ext
  simp only [edgePairRank, swapLastEdges_rank]
  omega

theorem eq_or_swap_of_edgePairRank {p q : Equiv.Perm (Fin 8)}
    (h : edgePairRank p = edgePairRank q) : q = p ∨ q = p * swapLastEdges := by
  let r := (permIndex 8) p
  let s := (permIndex 8) q
  have hpair : r.val / 2 = s.val / 2 := congrArg Fin.val h
  by_cases hrs : r = s
  · exact Or.inl ((permIndex 8).injective hrs.symm)
  · right
    apply (permIndex 8).injective
    apply Fin.ext
    rw [swapLastEdges_rank]
    have hne : r.val ≠ s.val := fun h => hrs (Fin.ext h)
    change s.val = 2 * (r.val / 2) + (1 - r.val % 2)
    omega

theorem edgePairRank_mul (a : Equiv.Perm (Fin 8)) {p q : Equiv.Perm (Fin 8)}
    (h : edgePairRank p = edgePairRank q) : edgePairRank (a * p) = edgePairRank (a * q) := by
  rcases eq_or_swap_of_edgePairRank h with rfl | rfl
  · rfl
  · rw [← mul_assoc, edgePairRank_swap]

def edgePairRepresentative (q : Fin 20160) : Equiv.Perm (Fin 8) :=
  (permIndex 8).symm ⟨2 * q.val, by
    have h := q.isLt
    change 2 * q.val < 40320
    omega⟩

@[simp] theorem edgePairRank_representative (q : Fin 20160) :
    edgePairRank (edgePairRepresentative q) = q := by
  apply Fin.ext
  simp only [edgePairRank, edgePairRepresentative, Equiv.apply_symm_apply]
  omega

def markedAction {arity n : Nat} {label : Axis} (e : Mark arity label ≃ Fin n) :
    preservedPhase →* Equiv.Perm (Fin n) where
  toFun p := e.permCongr (markedPermutation p arity label)
  map_one' := by
    apply Equiv.ext
    intro i
    change e (e.symm i) = i
    exact e.apply_symm_apply i
  map_mul' a b := by
    apply Equiv.ext
    intro i
    simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    rfl

abbrev corners := markedAction phaseCornerIndex
abbrev edges := markedAction phaseEdgeIndex
abbrev middle := markedAction phaseMiddleIndex

def parity : preservedPhase →* ℤˣ where
  toFun p := Equiv.Perm.sign (corners p) * Equiv.Perm.sign (edges p) * Equiv.Perm.sign (middle p)
  map_one' := by simp
  map_mul' a b := by simp only [map_mul]; ac_rfl

private def generatorsEven : Bool :=
  phaseTwoMoves.attach.all fun t => parity (phaseTwoTurn t.val t.property) == 1

set_option maxRecDepth 8192 in
private theorem generatorsEven_checked : generatorsEven = true := by
  decide +native

theorem parity_eq_one (p : preservedPhase) : parity p = 1 := by
  let subgroup := parity.ker.map preservedPhase.subtype
  have hsub : phaseTwoGroup ≤ subgroup := by
    rw [phaseTwoGroup, Subgroup.closure_le]
    rintro g hg
    change g ∈ phaseTwoMoves.map action at hg
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    refine ⟨phaseTwoTurn t ht, ?_, rfl⟩
    change parity (phaseTwoTurn t ht) = 1
    exact beq_iff_eq.mp (List.all_eq_true.mp generatorsEven_checked ⟨t, ht⟩ (List.mem_attach _ _))
  obtain ⟨q, hq, he⟩ := hsub (show p.val ∈ phaseTwoGroup from phaseTwoGroup_eq.symm ▸ p.property)
  have hqp : q = p := Subtype.ext he
  exact hqp ▸ hq

abbrev Coordinates := Fin 40320 × Fin 20160 × Fin 24

def coords (p : preservedPhase) : Coordinates :=
  ((permIndex 8) (corners p), edgePairRank (edges p), (permIndex 4) (middle p))

theorem coords_injective : Function.Injective coords := by
  intro p q he
  have hc : corners p = corners q := (permIndex 8).injective (congrArg Prod.fst he)
  have hm : middle p = middle q := (permIndex 4).injective (congrArg (fun x : Coordinates => x.2.2) he)
  have hp : parity p = parity q := (parity_eq_one p).trans (parity_eq_one q).symm
  change Equiv.Perm.sign (corners p) * Equiv.Perm.sign (edges p) * Equiv.Perm.sign (middle p) =
    Equiv.Perm.sign (corners q) * Equiv.Perm.sign (edges q) * Equiv.Perm.sign (middle q) at hp
  rw [hc, hm] at hp
  have hs := mul_left_cancel (mul_right_cancel hp)
  have hedge : edges p = edges q := by
    rcases eq_or_swap_of_edgePairRank (congrArg (fun x : Coordinates => x.2.1) he) with h | h
    · exact h.symm
    · rw [h, Equiv.Perm.sign_mul, swapLastEdges, Equiv.Perm.sign_swap (by decide : (6 : Fin 8) ≠ 7)] at hs
      have hbad : (1 : ℤˣ) = -1 := mul_left_cancel (by simpa only [mul_one] using hs)
      exact ((by decide : (1 : ℤˣ) ≠ -1) hbad).elim
  apply phaseCoordinates_injective
  refine Prod.ext (phaseCornerIndex.permCongr.injective hc) (Prod.ext
    (phaseEdgeIndex.permCongr.injective hedge) ?_)
  apply Function.Embedding.ext
  intro i
  exact congrArg (fun a : Equiv.Perm (Mark 2 .x) => a (middleWitness i))
    (phaseMiddleIndex.permCongr.injective hm)

theorem coords_bijective : Function.Bijective coords := by
  classical
  have : Finite preservedPhase := Finite.of_injective _ coords_injective
  have := Fintype.ofFinite preservedPhase
  have h : Fintype.card preservedPhase = Fintype.card Coordinates := by
    rw [← Nat.card_eq_fintype_card, ← phaseTwoGroup_eq, phaseTwoGroup_order]
    simp [Coordinates]
  let e := Fintype.equivOfCardEq h
  exact ⟨coords_injective, (Finite.injective_iff_surjective_of_equiv e).mp coords_injective⟩

def moveEdgePair (a : Equiv.Perm (Fin 8)) (i : Fin 20160) : Fin 20160 :=
  edgePairRank (a * edgePairRepresentative i)

theorem moveEdgePair_correct (a p : Equiv.Perm (Fin 8)) :
    moveEdgePair a (edgePairRank p) = edgePairRank (a * p) :=
  edgePairRank_mul _ (edgePairRank_representative _)

def step (a : preservedPhase) (q : Coordinates) : Coordinates :=
  ((permIndex 8) (corners a * (permIndex 8).symm q.1),
   moveEdgePair (edges a) q.2.1,
   (permIndex 4) (middle a * (permIndex 4).symm q.2.2))

theorem step_correct (a b : preservedPhase) : step a (coords b) = coords (a * b) := by
  simp only [step, coords, Equiv.symm_apply_apply, moveEdgePair_correct, map_mul]

end PairedPhaseTwo
end Rubik.Cube.Odd.HTM
