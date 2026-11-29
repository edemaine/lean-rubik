module

public import Rubik.OddHTMDiameterEndgameNineteenRaw
public import Rubik.OddHTMDiameterEndgame
import Mathlib.Tactic

/-! Recover the checked short pairs and solution words from the upgrade certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.DiameterEndgame.Nineteen

open DiameterJoint (Reply)

def shortReply (i : ShortIndex) : Reply :=
  ⟨packedField (shortRecord i >>> 22) 5 0, shortRecord i >>> 27⟩

def checkShort (i : ShortIndex) : Bool :=
  decide ((shortReply i).turnCount ≤ 19) &&
    checkDirect (shortFront i) (shortTail i) (shortReply i)

def shortBlockIndex (b : Fin 887) (i : Fin 32) : ShortIndex :=
  ⟨32 * b.val + i.val, by have := b.isLt; have := i.isLt; omega⟩

def oldBlockIndex (b : Fin 193) (i : Fin 32) : DirectIndex :=
  ⟨32 * b.val + i.val, by have := b.isLt; have := i.isLt; omega⟩

def checkShortBlock (b : Fin 887) : Bool :=
  (List.finRange 32).all fun i => checkShort (shortBlockIndex b i)

def checkOldBlock (b : Fin 193) : Bool :=
  (List.finRange 32).all fun i => checkOld (oldBlockIndex b i)

theorem route_of_check {i : FrontIndex} {j : TailIndex} {code : Nat}
    (h : checkUpgrade i j code = true) :
    ∃ (r : Route) (reversed : Bool), checkMatch i j r reversed = true ∧
      (lengthOf (frontRecord r.front) + lengthOf (tailRecord r.tail) ≤ 19 ∨
        ∃ d : ShortIndex, r.front = shortFront d ∧ r.tail = shortTail d) := by
  have h' := Bool.and_eq_true_iff.mp h
  refine ⟨targetRoute code, targetReversed code, h'.2, ?_⟩
  rcases Bool.or_eq_true_iff.mp h'.1 with hword | hpair
  · have hc : ¬code < directStart := Nat.not_lt_of_ge (of_decide_eq_true hword)
    exact Or.inr ⟨shortIndex code, by simp only [targetRoute, ite_eq_right hc],
      by simp only [targetRoute, ite_eq_right hc]⟩
  · exact Or.inl (of_decide_eq_true hpair)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem upgradeTails_eq (n : Fin 13) :
    upgradeTails n.val = (List.finRange 960).filter
      (fun j => decide (n.val + lengthOf (tailRecord j) = 20 ∨ j = difficultIndex ∧ 10 < n.val)) := by
  fin_cases n <;> decide +kernel

private theorem code_in_cases (a : Nat) (js : List TailIndex) (row : Nat) {j : TailIndex}
    (h : checkUpgradeCases a js row = true) (hj : j ∈ js) :
    ∃ code, checkUpgradeRecords a (tailRecord j) code = true := by
  induction js generalizing row with
  | nil => simp at hj
  | cons k ks ih =>
    simp only [checkUpgradeCases, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨_, h.1⟩
    · exact ih (row >>> 27) h.2 hj

theorem code_of_fitting_pair {i : FrontIndex} {j : TailIndex} {row : Nat}
    (hrow : checkUpgradeRow i row = true) (hlen : lengthOf (frontRecord i) ≤ 12)
    (hfit : fits i j = true) :
    lengthOf (frontRecord i) + lengthOf (tailRecord j) ≤ 19 ∨
      ∃ code, checkUpgrade i j code = true := by
  by_cases hshort : lengthOf (frontRecord i) + lengthOf (tailRecord j) ≤ 19
  · exact Or.inl hshort
  simp only [fits, fitsRecords, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hfit
  have hcase : lengthOf (frontRecord i) + lengthOf (tailRecord j) = 20 ∨
      j = difficultIndex ∧ 10 < lengthOf (frontRecord i) := by
    rcases hfit with hpair | hspecial
    · exact Or.inl (by omega)
    · exact Or.inr hspecial
  have htail : j ∈ upgradeTails (lengthOf (frontRecord i)) := by
    rw [upgradeTails_eq ⟨lengthOf (frontRecord i), by omega⟩]
    exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hcase⟩
  exact Or.inr (code_in_cases _ _ _ hrow htail)

end Rubik.Cube.Odd.HTM.DiameterEndgame.Nineteen
