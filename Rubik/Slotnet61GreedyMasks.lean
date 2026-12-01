module

public import Rubik.Slotnet61RareChoices
import Mathlib.Tactic

/-! Prefer the default option whenever the remaining splitter can finish.
Packed inverse images give counts back in the original input coordinates. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Network TwoOptionNetwork

theorem subtractBitmap_bit (bits other index : ℕ) :
    (subtractBitmap bits other).testBit index =
      (bits.testBit index && !(other.testBit index)) := by
  simp only [subtractBitmap, Nat.testBit_xor, Nat.testBit_and]
  cases bits.testBit index <;> simp

def defaultMask {n : ℕ} (stage : SwapOptions n) (tail : List (SwapOptions n))
    (target : BitVec n) : ℕ :=
  stagePreimageBitmap (stage false) (binaryReachable tail target)

def greedyBit {n : ℕ} (stage : SwapOptions n) (tail : List (SwapOptions n))
    (target x : BitVec n) : Bool :=
  !(defaultMask stage tail target).testBit x.toNat

theorem greedy_tail_routes {n : ℕ} (stage : SwapOptions n) (tail : List (SwapOptions n))
    (target x : BitVec n)
    (h : Routes ((stage :: tail).map fun t b => Rubik.eval bitSwap (t b)) x target) :
    Routes (tail.map fun t b => Rubik.eval bitSwap (t b))
      (Rubik.eval bitSwap (stage (greedyBit stage tail target x)) x) target := by
  have hf : (defaultMask stage tail target).testBit x.toNat = true ↔
      Routes (tail.map fun t b => Rubik.eval bitSwap (t b)) (Rubik.eval bitSwap (stage false) x) target := by
    rw [defaultMask, stagePreimageBitmap_testBit, binaryReachable_testBit]
  cases he : (defaultMask stage tail target).testBit x.toNat with
  | true => simpa only [greedyBit, he, Bool.not_true] using hf.mp he
  | false =>
      change ∃ b, Routes _ (Rubik.eval bitSwap (stage b) x) target at h
      obtain ⟨b, hb⟩ := h
      cases b
      · exact False.elim (by rw [he] at hf; exact Bool.false_ne_true (hf.mpr hb))
      · simpa only [greedyBit, he, Bool.not_false] using hb

def greedyPreimage {n : ℕ} (stage : SwapOptions n) (tail : List (SwapOptions n))
    (target : BitVec n) (data : ℕ) : ℕ :=
  let off := defaultMask stage tail target
  (stagePreimageBitmap (stage false) data &&& off) |||
    subtractBitmap (stagePreimageBitmap (stage true) data) off

theorem greedyPreimage_bit {n : ℕ} (stage : SwapOptions n) (tail : List (SwapOptions n))
    (target x : BitVec n) (data : ℕ) :
    (greedyPreimage stage tail target data).testBit x.toNat =
      data.testBit (Rubik.eval bitSwap (stage (greedyBit stage tail target x)) x).toNat := by
  simp only [greedyPreimage, greedyBit, Nat.testBit_or, Nat.testBit_and, subtractBitmap_bit,
    stagePreimageBitmap_testBit]
  cases (defaultMask stage tail target).testBit x.toNat <;> simp

def prefixRegion (valid first second : ℕ) (a b : Bool) : ℕ :=
  let region := if a then first else subtractBitmap valid first
  if b then region &&& second else subtractBitmap region second

def controlledPrefixPreimage {n : ℕ} (valid first second : ℕ) (s t : SwapOptions n) (data : ℕ) : ℕ :=
  let part a b := stagePreimageBitmap (s a ++ t b) data &&& prefixRegion valid first second a b
  part false false ||| part true false ||| part false true ||| part true true

theorem controlledPrefixPreimage_bit {n : ℕ} (valid first second : ℕ) (s t : SwapOptions n)
    (data : ℕ) (x : BitVec n) (hx : valid.testBit x.toNat = true) :
    (controlledPrefixPreimage valid first second s t data).testBit x.toNat =
      data.testBit (Rubik.eval bitSwap (t (second.testBit x.toNat))
        (Rubik.eval bitSwap (s (first.testBit x.toNat)) x)).toNat := by
  simp only [controlledPrefixPreimage, prefixRegion, Nat.testBit_or, Nat.testBit_and, subtractBitmap_bit,
    stagePreimageBitmap_testBit, Rubik.eval_append, Equiv.Perm.mul_apply, hx,
    Bool.false_eq_true, ite_false, ite_true]
  cases first.testBit x.toNat <;> cases second.testBit x.toNat <;> simp

def prefix24Preimage (data : ℕ) : ℕ :=
  controlledPrefixPreimage (weightBitmap 24 8) split24FirstOn split24SecondOn split24[0]! split24[1]! data

theorem prefix24Preimage_bit (data : ℕ) (x : BitVec 24) (hx : x.cpop.toNat = 8) :
    (prefix24Preimage data).testBit x.toNat =
      data.testBit (Rubik.eval bitSwap (split24[1]! (split24SecondOn.testBit x.toNat))
        (Rubik.eval bitSwap (split24[0]! (split24FirstOn.testBit x.toNat)) x)).toNat :=
  controlledPrefixPreimage_bit _ _ _ _ _ _ _ (by rw [weightBitmap_testBit, hx]; rfl)

/-- Mark inputs for which choosing the alternate option is necessary at this stage. -/
def forcedMask {n : ℕ} (stage : SwapOptions n) (tail : List (SwapOptions n))
    (target : BitVec n) : ℕ :=
  subtractBitmap (stagePreimageBitmap (stage true) (binaryReachable tail target))
    (defaultMask stage tail target)

theorem forcedMask_bit {n : ℕ} (stage : SwapOptions n) (tail : List (SwapOptions n))
    (target x : BitVec n)
    (h : Routes ((stage :: tail).map fun t b => Rubik.eval bitSwap (t b)) x target) :
    (forcedMask stage tail target).testBit x.toNat = greedyBit stage tail target x := by
  simp only [forcedMask, subtractBitmap_bit, greedyBit, stagePreimageBitmap_testBit]
  cases hd : (defaultMask stage tail target).testBit x.toNat with
  | true => simp
  | false =>
      have ht := greedy_tail_routes stage tail target x h
      simp only [greedyBit, hd, Bool.not_false] at ht
      simp [(binaryReachable_testBit _ _ _).mpr ht]

def split24ThirdOn : ℕ :=
  prefix24Preimage (forcedMask split24[2]! (split24.drop 3) 255#24)

def split24FourthOn : ℕ :=
  prefix24Preimage (greedyPreimage split24[2]! (split24.drop 3) 255#24
    (forcedMask split24[3]! (split24.drop 4) 255#24))

def split24FifthOn : ℕ :=
  prefix24Preimage (greedyPreimage split24[2]! (split24.drop 3) 255#24
    (greedyPreimage split24[3]! (split24.drop 4) 255#24
      (forcedMask split24[4]! (split24.drop 5) 255#24)))

def split16SecondOn : ℕ :=
  greedyPreimage split16[0]! (split16.drop 1) 255#16
    (forcedMask split16[1]! (split16.drop 2) 255#16)

def split16ThirdOn : ℕ :=
  greedyPreimage split16[0]! (split16.drop 1) 255#16
    (greedyPreimage split16[1]! (split16.drop 2) 255#16
      (forcedMask split16[2]! (split16.drop 3) 255#16))

/-- Mark the inputs that need the alternate first option of a finisher. -/
def finisherOn (g : Fin 3) : ℕ :=
  forcedMask (finish g)[0]! ((finish g).drop 1) 15#8

end Rubik.Cube.Slotnet61
