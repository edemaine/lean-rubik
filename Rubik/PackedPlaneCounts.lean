module

public import Rubik.PackedFieldPerm
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

/-! Count independent packed lanes in parallel. The list stores the
successive binary digits of every lane, with the low digit first. -/

@[expose] public section

namespace Rubik.PackedDigits

def planeCount (lane : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => (p.testBit lane).toNat + 2 * planeCount lane ps

def incrementPlanes (carry : Nat) : List Nat → List Nat
  | [] => if carry = 0 then [] else [carry]
  | p :: ps =>
    if carry = 0 then p :: ps else
      forceNat (p ^^^ carry) fun bit =>
      forceNat (p &&& carry) fun next => bit :: incrementPlanes next ps

theorem planeCount_incrementPlanes (lane carry : Nat) (ps : List Nat) :
    planeCount lane (incrementPlanes carry ps) = (carry.testBit lane).toNat + planeCount lane ps := by
  induction ps generalizing carry with
  | nil => by_cases hc : carry = 0 <;> simp [incrementPlanes, planeCount, hc]
  | cons p ps ih =>
    by_cases hc : carry = 0
    · simp [incrementPlanes, hc]
    rw [incrementPlanes, ite_eq_right hc, forceNat_eq, forceNat_eq, planeCount, ih, planeCount,
      Nat.testBit_xor, Nat.testBit_and]
    cases p.testBit lane <;> cases carry.testBit lane <;> simp
    omega

def addPlaneCounts (carry : Nat) : List Nat → List Nat → List Nat
  | [], bs => incrementPlanes carry bs
  | as, [] => incrementPlanes carry as
  | a :: as, b :: bs =>
    forceNat (a ^^^ b) fun both =>
    forceNat (both ^^^ carry) fun bit =>
    forceNat ((a &&& b) ||| (both &&& carry)) fun next =>
      bit :: addPlaneCounts next as bs

theorem planeCount_addPlaneCounts (lane carry : Nat) (as bs : List Nat) :
    planeCount lane (addPlaneCounts carry as bs) =
      (carry.testBit lane).toNat + planeCount lane as + planeCount lane bs := by
  induction as generalizing carry bs with
  | nil => simp [addPlaneCounts, planeCount_incrementPlanes, planeCount]
  | cons a as ih =>
    cases bs with
    | nil => simp [addPlaneCounts, planeCount_incrementPlanes, planeCount]
    | cons b bs =>
      rw [addPlaneCounts, forceNat_eq, forceNat_eq, forceNat_eq, planeCount, ih, planeCount,
        planeCount, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
        Nat.testBit_xor]
      cases a.testBit lane <;> cases b.testBit lane <;> cases carry.testBit lane <;> simp <;> omega

def sumPlaneCounts (xs : List (List Nat)) : List Nat := xs.foldr (addPlaneCounts 0) []

theorem planeCount_sumPlaneCounts (lane : Nat) (xs : List (List Nat)) :
    planeCount lane (sumPlaneCounts xs) = (xs.map (planeCount lane)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumPlaneCounts, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [planeCount_addPlaneCounts, ih, Nat.zero_testBit, Bool.toNat_false, Nat.zero_add]

/-- Sum corresponding bits of consecutive fixed-width blocks. -/
def countBlocks (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, data =>
    forceNat (data % 2 ^ width) fun low =>
    forceNat (data >>> width) fun rest =>
      incrementPlanes low (countBlocks width n rest)

theorem planeCount_countBlocks (width n data lane : Nat) (hlane : lane < width) :
    planeCount lane (countBlocks width n data) =
      ∑ j ∈ Finset.range n, (data.testBit (width * j + lane)).toNat := by
  induction n generalizing data with
  | zero => simp [countBlocks, planeCount]
  | succ n ih =>
    rw [countBlocks, forceNat_eq, forceNat_eq, planeCount_incrementPlanes, ih,
      Nat.testBit_mod_two_pow, decide_eq_true hlane, Bool.true_and, Finset.sum_range_succ']
    simp only [Nat.testBit_shiftRight, Nat.mul_zero, Nat.zero_add]
    rw [add_comm (data.testBit lane).toNat]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.mul_succ]
    congr 2
    omega

end Rubik.PackedDigits
