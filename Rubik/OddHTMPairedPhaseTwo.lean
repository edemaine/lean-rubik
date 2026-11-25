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

/-- Swapping the last two domain indices toggles the low factorial digit. -/
private def swapFinal (n : Nat) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))

private theorem swapFinal_succ_zero (n : Nat) : swapFinal (n + 1) 0 = 0 := by
  have ha : (Fin.last (n + 1)).castSucc ≠ (0 : Fin (n + 3)) := by
    intro h
    have h' := congrArg Fin.val h
    change n + 1 = 0 at h'
    omega
  have hb : Fin.last (n + 2) ≠ (0 : Fin (n + 3)) := by
    intro h
    have h' := congrArg Fin.val h
    change n + 2 = 0 at h'
    omega
  rw [swapFinal, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

private theorem swapFinal_succ_apply (n : Nat) (i : Fin (n + 2)) :
    swapFinal (n + 1) i.succ = (swapFinal n i).succ := by
  have ha : (Fin.last n).castSucc.succ = (Fin.last (n + 1)).castSucc := Fin.ext rfl
  have hb : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.ext rfl
  simp only [swapFinal, ← ha, ← hb, Equiv.swap_apply_def, Fin.succ_inj]
  split
  · rfl
  · split <;> rfl

private theorem swapFinal_decompose (n : Nat) (a : Fin (n + 3)) (p : Equiv.Perm (Fin (n + 2))) :
    Equiv.Perm.decomposeFin.symm (a, p) * swapFinal (n + 1) =
      Equiv.Perm.decomposeFin.symm (a, p * swapFinal n) := by
  apply Equiv.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Equiv.Perm.mul_apply, swapFinal_succ_zero, Equiv.Perm.decomposeFin_symm_apply_zero]
  · simp only [Equiv.Perm.mul_apply, swapFinal_succ_apply, Equiv.Perm.decomposeFin_symm_apply_succ]

private theorem permIndex_mul_swapFinal (n : Nat) (p : Equiv.Perm (Fin (n + 2))) :
    ((permIndex (n + 2)) (p * swapFinal n)).val =
      2 * (((permIndex (n + 2)) p).val / 2) + (1 - ((permIndex (n + 2)) p).val % 2) := by
  induction n with
  | zero =>
    obtain ⟨⟨a, q⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective p
    rw [show q = 1 from Subsingleton.elim _ _]
    fin_cases a <;> decide +kernel
  | succ n ih =>
    obtain ⟨⟨a, q⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective p
    rw [swapFinal_decompose, permIndex_decomposed, permIndex_decomposed, ih]
    have hfact : 2 ∣ (n + 2).factorial := by
      simpa only [show (2 : Nat).factorial = 2 by decide] using
        Nat.factorial_dvd_factorial (show 2 ≤ n + 2 by omega)
    have hoffset : ((n + 2).factorial * a.val) % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hfact _)
    omega

theorem swapLastEdges_rank (p : Equiv.Perm (Fin 8)) :
    ((permIndex 8) (p * swapLastEdges)).val =
      2 * (((permIndex 8) p).val / 2) + (1 - ((permIndex 8) p).val % 2) := by
  exact permIndex_mul_swapFinal 6 p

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
  decide +kernel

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
