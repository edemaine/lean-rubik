module

public import Rubik.Slotnet61LookaheadReplay
public import Rubik.Slotnet61LookaheadPacket
import Mathlib.Tactic

/-! Inverse replay and parallel tests for matching pulled-back palette partitions. -/

@[expose] public section

open Rubik.Cube.Slotnet61 Rubik.Network Rubik.PackedDigits

namespace Rubik.Cube.Slotnet61.Lookahead

def reverseOptions {n : Nat} (stages : List (SwapOptions n)) : List (SwapOptions n) :=
  stages.reverse.map fun t b => (t b).reverse

private theorem chosen_append {n : Nat} (a b : List (SwapOptions n))
    (x y : List Bool) (h : a.length = x.length) :
    chosenSwaps (a ++ b) (x ++ y) = chosenSwaps a x ++ chosenSwaps b y := by
  simp only [chosenSwaps, List.zipWith_append h, List.flatten_append]

theorem reverseOptions_chosen {n : Nat} (stages : List (SwapOptions n)) (bs : List Bool)
    (h : stages.length = bs.length) :
    chosenSwaps (reverseOptions stages) bs.reverse = (chosenSwaps stages bs).reverse := by
  induction stages generalizing bs with
  | nil =>
    cases bs <;> simp_all [reverseOptions, chosenSwaps]
  | cons t ts ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have he : (reverseOptions ts).length = bs.reverse.length := by simp [reverseOptions, h]
      rw [show reverseOptions (t :: ts) = reverseOptions ts ++ [fun a => (t a).reverse] by
        simp [reverseOptions]]
      rw [List.reverse_cons, chosen_append _ _ _ _ he, ih bs h]
      simp only [chosenSwaps, List.zipWith_cons_cons, List.zipWith_nil_left,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.reverse_append]

private theorem colorSwap_reverse {n : Nat} {D : Type*} (ss : List (Fin n × Fin n)) :
    eval (colorSwap (C := D)) ss.reverse = (eval colorSwap ss).symm := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.reverse_cons, eval_append, eval_cons, ih, eval_cons, eval_nil, one_mul]
    rfl

/-- Parallel inverse replay of every recorded route in a packet. -/
def reverseReplay {n : Nat} (width : Nat)
    (stages : List (SwapOptions n)) (acts : List Nat) (bits : Nat) : Nat :=
  runPackedStrict width (reverseOptions stages) acts.reverse bits

theorem readLane_reverseReplay {n width j : Nat} (hj : j < width)
    (stages : List (SwapOptions n)) (acts : List Nat) (bits : Nat)
    (h : stages.length = acts.length) :
    readLane width j (reverseReplay width stages acts bits) =
      (eval colorSwap (chosenSwaps stages (acts.map fun a => a.testBit j))).symm (readLane width j bits) := by
  change readLane (n := n) width j
      (runPackedStrict width (reverseOptions stages) acts.reverse bits) = _
  rw [runPackedStrict_eq, readLane_runPacked hj, List.map_reverse,
    reverseOptions_chosen _ _ (by simpa using h), colorSwap_reverse]

/-- Collapse the bit planes in a packet by OR-ing every lane independently. -/
def orWires (width : Nat) : Nat → Nat → Nat
  | 0, bits => bits
  | k + 1, bits => forceNat (bits ||| (bits >>> width)) (orWires (2 * width) k)

theorem orWires_testBit (width k bits j : Nat) :
    (orWires width k bits).testBit j = true ↔ ∃ i < 2 ^ k, bits.testBit (i * width + j) = true := by
  induction k generalizing width bits with
  | zero => simp [orWires]
  | succ k ih =>
    simp only [orWires, forceNat_eq, ih, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
    have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
    constructor
    · rintro ⟨i, hi, h | h⟩
      · refine ⟨2 * i, by omega, ?_⟩
        convert h using 2
        ring
      · refine ⟨2 * i + 1, by omega, ?_⟩
        convert h using 2
        ring
    · rintro ⟨i, hi, h⟩
      have hdiv : i / 2 < 2 ^ k := by omega
      refine ⟨i / 2, hdiv, ?_⟩
      by_cases he : i % 2 = 0
      · left
        convert h using 2
        have hid : i = 2 * (i / 2) := by omega
        nth_rw 2 [hid]
        ring
      · right
        convert h using 2
        have hid : i = 2 * (i / 2) + 1 := by omega
        nth_rw 2 [hid]
        ring

def equalWireLanes24 (width a b : Nat) : Nat :=
  (2 ^ width - 1) ^^^ (orWires width 5 ((a ^^^ b) % 2 ^ (24 * width)) % 2 ^ width)

theorem equalWireLanes24_testBit {width j : Nat} (hj : j < width) (a b : Nat) :
    (equalWireLanes24 width a b).testBit j =
      decide (readLane (n := 24) width j a = readLane width j b) := by
  have hone : (2 ^ width - 1).testBit j = true := by simp [Nat.testBit_two_pow_sub_one, hj]
  have aux : (orWires width 5 ((a ^^^ b) % 2 ^ (24 * width))).testBit j = true ↔
      ∃ i : Fin 24, readLane width j a i ≠ readLane width j b i := by
    rw [orWires_testBit]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Bool.and_eq_true, decide_eq_true_eq]
    have hWire (i : Nat) : i * width + j < 24 * width ↔ i < 24 := by
      constructor
      · intro h
        by_contra hn
        have hd := Nat.mul_le_mul_right width (Nat.le_of_not_gt hn)
        omega
      · intro h
        have hd := Nat.mul_le_mul_right width (show i + 1 ≤ 24 by omega)
        rw [Nat.add_mul] at hd
        omega
    have hx (x y : Bool) : (x ^^ y) = true ↔ x ≠ y := by cases x <;> cases y <;> decide
    simp only [hWire, readLane, hx]
    constructor
    · rintro ⟨i, _, hi, hne⟩
      exact ⟨⟨i, hi⟩, hne⟩
    · rintro ⟨i, hne⟩
      exact ⟨i, i.isLt.trans (by decide), i.isLt, hne⟩
  rw [equalWireLanes24, Nat.testBit_xor, hone, Nat.testBit_mod_two_pow]
  simp only [hj, decide_true, Bool.true_and, Bool.true_xor]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true', ← Bool.not_eq_true, aux, decide_eq_true_eq]
  push Not
  exact funext_iff.symm


/-- Test whether two packed partitions agree on a group, allowing the two
sides of a partition to be interchanged. -/
def partitionMatches (width group a b : Nat) : Nat :=
  forceNat ((a ^^^ b) &&& group) fun diff =>
    equalWireLanes24 width diff 0 ||| equalWireLanes24 width (diff ^^^ group) 0

theorem partitionMatches_testBit {width j : Nat} (hj : j < width) (group a b : Nat) :
    (partitionMatches width group a b).testBit j = decide
      ((∀ i : Fin 24, readLane width j group i = true → readLane width j a i = readLane width j b i) ∨
        (∀ i : Fin 24, readLane width j group i = true → readLane width j a i ≠ readLane width j b i)) := by
  have hEqual (x y g : Bool) : ((x ^^ y) && g) = false ↔ (g = true → x = y) := by
    cases x <;> cases y <;> cases g <;> decide
  have hCompl (x y g : Bool) : (((x ^^ y) && g) ^^ g) = false ↔ (g = true → x ≠ y) := by
    cases x <;> cases y <;> cases g <;> decide
  apply Bool.eq_iff_iff.mpr
  simp only [partitionMatches, forceNat_eq, Nat.testBit_or, Bool.or_eq_true, equalWireLanes24_testBit hj,
    decide_eq_true_eq, funext_iff]
  simp only [readLane, Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit, hEqual, hCompl]

end Rubik.Cube.Slotnet61.Lookahead
