module

public import Rubik.Slotnet61LookaheadRoutes
public import Rubik.PackedBitCount
import Mathlib.Data.BitVec

/-! The two mask-only prefix decisions of the two-finalist policy. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

private def dropBits (bitmap remove : Nat) : Nat :=
  bitmap ^^^ (bitmap &&& remove)

private theorem dropBits_testBit (bitmap remove i : Nat) :
    (dropBits bitmap remove).testBit i = (bitmap.testBit i && !remove.testBit i) := by
  simp only [dropBits, Nat.testBit_xor, Nat.testBit_and]
  cases bitmap.testBit i <;> cases remove.testBit i <;> decide

private def reachableAfterOne : Nat := binaryReachable (split24.drop 1) 255#24
private def reachableAfterTwo : Nat := binaryReachable (split24.drop 2) 255#24
private def stage0 : SwapOptions 24 := split24[0]'(by decide)
private def stage1 : SwapOptions 24 := split24[1]'(by decide)

private def preferOffFirst : Nat := stagePreimageBitmap (stage0 false) reachableAfterOne
private def preferOnSecond : Nat := stagePreimageBitmap (stage1 true) reachableAfterTwo

/-- The first routing decision prefers the off branch whenever it can finish.
The second routing decision prefers the on branch. Both depend only on the
first eight-of-twenty-four mask. -/
def firstGoodPrefix (x : BitVec 24) : Bool × Bool :=
  let first := !preferOffFirst.testBit x.toNat
  (first, preferOnSecond.testBit (eval bitSwap (stage0 first) x).toNat)

/-- The first mask after applying both mask-only decisions. -/
def firstGoodAfterPrefix (x : BitVec 24) : BitVec 24 :=
  eval bitSwap (stage1 (firstGoodPrefix x).2)
    (eval bitSwap (stage0 (firstGoodPrefix x).1) x)

private theorem split24_eq_cons : split24 = stage0 :: stage1 :: split24.drop 2 := by rfl

theorem firstGoodPrefix_routes (x : BitVec 24) (hx : x.cpop.toNat = 8) :
    Routes ((split24.drop 2).map fun t b => eval bitSwap (t b))
      (firstGoodAfterPrefix x) 255#24 := by
  unfold firstGoodAfterPrefix
  have h := routes_of_binaryReachable_eq split24Checked hx
  rw [split24_eq_cons] at h
  have hs : split24.drop 1 = stage1 :: split24.drop 2 := by rfl
  have h₁ (b : Bool) :
      reachableAfterOne.testBit (eval bitSwap (stage0 b) x).toNat = true ↔
        Routes ((stage1 :: split24.drop 2).map fun t b => eval bitSwap (t b))
          (eval bitSwap (stage0 b) x) 255#24 := by
    rw [← hs]
    exact binaryReachable_testBit _ _ _
  let a := (firstGoodPrefix x).1
  let y := eval bitSwap (stage0 a) x
  have hy : reachableAfterOne.testBit y.toNat = true := by
    have he : preferOffFirst.testBit x.toNat =
        reachableAfterOne.testBit (eval bitSwap (stage0 false) x).toNat :=
      stagePreimageBitmap_testBit _ _ _
    change ∃ b, Routes ((stage1 :: split24.drop 2).map fun t b => eval bitSwap (t b))
      (eval bitSwap (stage0 b) x) 255#24 at h
    obtain ⟨b,hb⟩ := h
    cases hf : preferOffFirst.testBit x.toNat with
    | true =>
      change reachableAfterOne.testBit (eval bitSwap (stage0 (!preferOffFirst.testBit x.toNat)) x).toNat = true
      rw [hf]
      exact he.symm.trans hf
    | false =>
      cases b with
      | false => exact False.elim (by rw [(h₁ false).mpr hb] at he; simp [hf] at he)
      | true =>
        change reachableAfterOne.testBit (eval bitSwap (stage0 (!preferOffFirst.testBit x.toNat)) x).toNat = true
        rw [hf]
        exact (h₁ true).mpr hb
  have hr := (binaryReachable_testBit _ 255#24 y).mp hy
  rw [hs] at hr
  change ∃ b, Routes ((split24.drop 2).map fun t b => eval bitSwap (t b))
    (eval bitSwap (stage1 b) y) 255#24 at hr
  obtain ⟨b,hb⟩ := hr
  have he : preferOnSecond.testBit y.toNat =
      reachableAfterTwo.testBit (eval bitSwap (stage1 true) y).toNat :=
    stagePreimageBitmap_testBit _ _ _
  change Routes _ (eval bitSwap (stage1 (preferOnSecond.testBit y.toNat)) y) _
  cases hf : preferOnSecond.testBit y.toNat with
  | true =>
    exact (binaryReachable_testBit _ _ _).mp (he.symm.trans hf)
  | false =>
    cases b with
    | false => exact hb
    | true =>
      have ht := (binaryReachable_testBit _ 255#24 (eval bitSwap (stage1 true) y)).mpr hb
      change reachableAfterTwo.testBit (eval bitSwap (stage1 true) y).toNat = true at ht
      rw [ht] at he
      simp [hf] at he

def firstGoodExtend (x : BitVec 24)
    (r : Route (split24.drop 2) (firstGoodAfterPrefix x) 255#24) :
    Route split24 x 255#24 :=
  Route.prepend stage0 (firstGoodPrefix x).1
    (Route.prepend stage1 (firstGoodPrefix x).2 r)

private def rareFirst : Nat := dropBits (weightBitmap 24 8) preferOffFirst
private def rareSecond : Nat :=
  dropBits ((weightBitmap 24 8) &&& preferOffFirst) (stagePreimageBitmap (stage0 false) preferOnSecond) |||
    dropBits rareFirst (stagePreimageBitmap (stage0 true) preferOnSecond)

private theorem rareFirst_testBit (x : BitVec 24) :
    rareFirst.testBit x.toNat = (decide (x.cpop.toNat = 8) && (firstGoodPrefix x).1) := by
  rw [rareFirst, dropBits_testBit, weightBitmap_testBit]
  rfl

private theorem rareSecond_testBit (x : BitVec 24) :
    rareSecond.testBit x.toNat = (decide (x.cpop.toNat = 8) && !(firstGoodPrefix x).2) := by
  simp only [rareSecond, Nat.testBit_or, dropBits_testBit, Nat.testBit_and, weightBitmap_testBit,
    rareFirst_testBit, firstGoodPrefix, stagePreimageBitmap_testBit]
  cases preferOffFirst.testBit x.toNat <;> simp

private def countPow : Nat → Nat → Nat
  | 0, bits => countSetBits 1 bits
  | k + 1, bits =>
    if bits = 0 then 0
    else
      let span := 2 ^ k
      countPow k (bits % 2 ^ span) + countPow k (bits >>> span)

private theorem countPow_eq (k bits : Nat) : countPow k bits = countSetBits (2 ^ k) bits := by
  induction k generalizing bits with
  | zero => rfl
  | succ k ih =>
    by_cases hz : bits = 0
    · subst bits
      have h : (0 : Nat).testBit = fun _ => false := funext Nat.zero_testBit
      simp [countPow, countSetBits, h]
    rw [countPow, ite_eq_right hz]
    dsimp only
    rw [ih, ih, pow_succ, Nat.mul_two, countSetBits_split]
    congr 1
    unfold countSetBits
    apply List.countP_congr
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    simp only [List.mem_range.mp hi, decide_true, Bool.true_and]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem prefix_counts : countPow 24 rareFirst = 355 ∧ countPow 24 rareSecond = 10641 := by
  decide +kernel

/-- Exactly 355 first masks use the rare first decision. -/
theorem firstGoodPrefix_first_count :
    Nat.card {x : BitVec 24 // x.cpop.toNat = 8 ∧ (firstGoodPrefix x).1 = true} = 355 := by
  let e := Equiv.subtypeEquiv
    (p := fun x : BitVec 24 => x.cpop.toNat = 8 ∧ (firstGoodPrefix x).1 = true)
    (q := fun i : Fin (2 ^ 24) => rareFirst.testBit i.val = true)
    (BitVec.equivFin (m := 24)).toEquiv (fun x => by
    change x.cpop.toNat = 8 ∧ (firstGoodPrefix x).1 = true ↔ rareFirst.testBit x.toNat = true
    rw [rareFirst_testBit, Bool.and_eq_true, decide_eq_true_eq])
  exact (Nat.card_congr e).trans ((card_setBits _ _).trans
    ((countPow_eq _ _).symm.trans prefix_counts.1))

/-- Exactly 10,641 first masks use the rare second decision. -/
theorem firstGoodPrefix_second_count :
    Nat.card {x : BitVec 24 // x.cpop.toNat = 8 ∧ (firstGoodPrefix x).2 = false} = 10641 := by
  let e := Equiv.subtypeEquiv
    (p := fun x : BitVec 24 => x.cpop.toNat = 8 ∧ (firstGoodPrefix x).2 = false)
    (q := fun i : Fin (2 ^ 24) => rareSecond.testBit i.val = true)
    (BitVec.equivFin (m := 24)).toEquiv (fun x => by
    change x.cpop.toNat = 8 ∧ (firstGoodPrefix x).2 = false ↔ rareSecond.testBit x.toNat = true
    rw [rareSecond_testBit, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'])
  exact (Nat.card_congr e).trans ((card_setBits _ _).trans
    ((countPow_eq _ _).symm.trans prefix_counts.2))

end Rubik.Cube.Slotnet61.Lookahead
