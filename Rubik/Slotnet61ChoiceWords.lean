module

public import Rubik.Slotnet61RareRates
public import Rubik.Slotnet61GreedyMasks
import Mathlib.Tactic

/-! Select a route from the binary mask alone. This keeps the other colors
available for the smaller split without biasing the choice word. -/

public section

namespace Rubik.Cube.Slotnet61

open Network TwoOptionNetwork

/-- The wire swaps selected by a stagewise choice word. -/
@[expose] def chosenSwaps {n : ℕ} (stages : List (SwapOptions n)) (bits : List Bool) :
    List (Fin n × Fin n) :=
  (stages.zipWith (fun t b => t b) bits).flatten

theorem exists_choice_word {n : ℕ} {S : Type*} (actions : (Fin n × Fin n) → Equiv.Perm S)
    (stages : List (SwapOptions n)) (input target : S)
    (h : Routes (stages.map fun t b => eval actions (t b)) input target) :
    ∃ bits : List Bool, bits.length = stages.length ∧
      eval actions (chosenSwaps stages bits) input = target := by
  induction stages generalizing input with
  | nil => exact ⟨[], rfl, h⟩
  | cons t ts ih =>
    obtain ⟨b, htail⟩ := h
    obtain ⟨bits, hlen, hfinish⟩ := ih _ htail
    refine ⟨b :: bits, by simp [hlen], ?_⟩
    simpa only [chosenSwaps, List.zipWith_cons_cons, List.flatten_cons,
      eval_append, Equiv.Perm.mul_apply] using hfinish

theorem eval_chosenSwaps_cons {n : ℕ} {S : Type*}
    (actions : (Fin n × Fin n) → Equiv.Perm S) (stage : SwapOptions n)
    (stages : List (SwapOptions n)) (b : Bool) (bits : List Bool) (input : S) :
    eval actions (chosenSwaps (stage :: stages) (b :: bits)) input =
      eval actions (chosenSwaps stages bits) (eval actions (stage b) input) := by
  simp only [chosenSwaps, List.zipWith_cons_cons, List.flatten_cons,
    eval_append, Equiv.Perm.mul_apply]

/-- Follow greedy choices on the remaining suffix. -/
def greedyWord {n : ℕ} (target : BitVec n) : List (SwapOptions n) → BitVec n → List Bool
  | [], _ => []
  | t :: ts, x =>
    let b := greedyBit t ts target x
    b :: greedyWord target ts (eval bitSwap (t b) x)

theorem greedyWord_first {n : ℕ} (target : BitVec n) (t : SwapOptions n)
    (ts : List (SwapOptions n)) (x : BitVec n) :
    (greedyWord target (t :: ts) x)[0]? = some (greedyBit t ts target x) := by
  simp only [greedyWord, List.getElem?_cons_zero]

theorem greedyWord_routes {n : ℕ} (target : BitVec n) (ts : List (SwapOptions n)) (x : BitVec n)
    (h : Routes (ts.map fun t b => eval bitSwap (t b)) x target) :
    eval bitSwap (chosenSwaps ts (greedyWord target ts x)) x = target := by
  induction ts generalizing x with
  | nil => exact h
  | cons t ts ih =>
    rw [greedyWord, eval_chosenSwaps_cons]
    exact ih _ (greedy_tail_routes t ts target x h)

theorem greedyWord_length {n : ℕ} (target : BitVec n) (ts : List (SwapOptions n)) (x : BitVec n) :
    (greedyWord target ts x).length = ts.length := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih => simp only [greedyWord, List.length_cons, ih]

def seededWord {n : ℕ} (target : BitVec n) (s t : SwapOptions n) (ts : List (SwapOptions n))
    (x : BitVec n) (a b : Bool) : List Bool :=
  a :: b :: greedyWord target ts (eval bitSwap (t b) (eval bitSwap (s a) x))

theorem seededWord_routes {n : ℕ} (target : BitVec n) (s t : SwapOptions n)
    (ts : List (SwapOptions n)) (x : BitVec n) (a b : Bool)
    (h : Routes (ts.map fun u c => eval bitSwap (u c))
      (eval bitSwap (t b) (eval bitSwap (s a) x)) target) :
    eval bitSwap (chosenSwaps (s :: t :: ts) (seededWord target s t ts x a b)) x = target := by
  simp only [seededWord, eval_chosenSwaps_cons]
  exact greedyWord_routes _ _ _ h

def split24ChoiceWord (x : EightMask 24) : List Bool :=
  seededWord 255#24 split24[0]! split24[1]! (split24.drop 2) x.val
    (split24FirstOn.testBit x.val.toNat) (split24SecondOn.testBit x.val.toNat)

def split16ChoiceWord (x : EightMask 16) : List Bool := greedyWord 255#16 split16 x.val

private theorem split24_parts : split24 = split24[0]! :: split24[1]! :: split24.drop 2 := rfl

theorem split24ChoiceWord_routes (x : EightMask 24) :
    eval bitSwap (chosenSwaps split24 (split24ChoiceWord x)) x.val = 255#24 := by
  nth_rw 1 [split24_parts]
  rw [split24ChoiceWord]
  exact seededWord_routes _ _ _ _ _ _ _ (split24_route_after_rare_choices x.val x.property)

theorem split16ChoiceWord_routes (x : EightMask 16) :
    eval bitSwap (chosenSwaps split16 (split16ChoiceWord x)) x.val = 255#16 :=
  greedyWord_routes _ _ _ (routes_of_binaryReachable_eq split16Checked x.property)

theorem split24ChoiceWord_length (x : EightMask 24) :
    (split24ChoiceWord x).length = split24.length := by
  simp only [split24ChoiceWord, seededWord, List.length_cons, greedyWord_length]
  rfl

theorem split16ChoiceWord_length (x : EightMask 16) :
    (split16ChoiceWord x).length = split16.length := greedyWord_length _ _ _

/-- The first three greedy bits of a suffix agree with their pulled-back masks. -/
theorem greedyWord_bits {n : ℕ} (t₀ t₁ t₂ : SwapOptions n) (tail : List (SwapOptions n))
    (target x : BitVec n)
    (h : Routes ((t₀ :: t₁ :: t₂ :: tail).map fun t b => eval bitSwap (t b)) x target) :
    let ts₁ := t₁ :: t₂ :: tail
    let ts₂ := t₂ :: tail
    let bits := greedyWord target (t₀ :: ts₁) x
    bits[0]? = some ((forcedMask t₀ ts₁ target).testBit x.toNat) ∧
    bits[1]? = some ((greedyPreimage t₀ ts₁ target (forcedMask t₁ ts₂ target)).testBit x.toNat) ∧
    bits[2]? = some ((greedyPreimage t₀ ts₁ target
      (greedyPreimage t₁ ts₂ target (forcedMask t₂ tail target))).testBit x.toNat) := by
  dsimp only
  let y := eval bitSwap (t₀ (greedyBit t₀ (t₁ :: t₂ :: tail) target x)) x
  let z := eval bitSwap (t₁ (greedyBit t₁ (t₂ :: tail) target y)) y
  have hy := greedy_tail_routes t₀ _ target x h
  have hz := greedy_tail_routes t₁ _ target y hy
  have h₀ := forcedMask_bit t₀ (t₁ :: t₂ :: tail) target x h
  have h₁ := forcedMask_bit t₁ (t₂ :: tail) target y hy
  have h₂ := forcedMask_bit t₂ tail target z hz
  refine ⟨congrArg some h₀.symm, ?_, ?_⟩
  · rw [greedyPreimage_bit]
    exact congrArg some h₁.symm
  · rw [greedyPreimage_bit, greedyPreimage_bit]
    exact congrArg some h₂.symm

private theorem seededWord_bits {n : ℕ} (s t t₀ t₁ t₂ : SwapOptions n) (tail : List (SwapOptions n))
    (target x : BitVec n) (valid first second : ℕ) (hx : valid.testBit x.toNat = true)
    (h : Routes ((t₀ :: t₁ :: t₂ :: tail).map fun t b => eval bitSwap (t b))
      (eval bitSwap (t (second.testBit x.toNat)) (eval bitSwap (s (first.testBit x.toNat)) x)) target) :
    let bits := seededWord target s t (t₀ :: t₁ :: t₂ :: tail) x (first.testBit x.toNat) (second.testBit x.toNat)
    let ts₁ := t₁ :: t₂ :: tail
    let ts₂ := t₂ :: tail
    let pre := controlledPrefixPreimage valid first second s t
    bits[2]? = some ((pre (forcedMask t₀ ts₁ target)).testBit x.toNat) ∧
    bits[3]? = some ((pre (greedyPreimage t₀ ts₁ target (forcedMask t₁ ts₂ target))).testBit x.toNat) ∧
    bits[4]? = some ((pre (greedyPreimage t₀ ts₁ target
      (greedyPreimage t₁ ts₂ target (forcedMask t₂ tail target)))).testBit x.toNat) := by
  dsimp only
  simp only [seededWord, List.getElem?_cons_succ, controlledPrefixPreimage_bit valid first second s t _ x hx]
  exact greedyWord_bits t₀ t₁ t₂ tail target _ h

theorem split24ChoiceWord_prefix (x : EightMask 24) :
    (split24ChoiceWord x)[0]? = some (split24FirstOn.testBit x.val.toNat) ∧
    (split24ChoiceWord x)[1]? = some (split24SecondOn.testBit x.val.toNat) :=
  ⟨rfl, rfl⟩

theorem split24ChoiceWord_bits (x : EightMask 24) :
    (split24ChoiceWord x)[2]? = some (split24ThirdOn.testBit x.val.toNat) ∧
    (split24ChoiceWord x)[3]? = some (split24FourthOn.testBit x.val.toNat) ∧
    (split24ChoiceWord x)[4]? = some (split24FifthOn.testBit x.val.toNat) :=
  seededWord_bits split24[0]! split24[1]! split24[2]! split24[3]! split24[4]! (split24.drop 5)
    255#24 x.val (weightBitmap 24 8) split24FirstOn split24SecondOn
    (by rw [weightBitmap_testBit, x.property]; rfl)
    (split24_route_after_rare_choices x.val x.property)

theorem split16ChoiceWord_bits (x : EightMask 16) :
    (split16ChoiceWord x)[0]? = some (split16FirstOn.testBit x.val.toNat) ∧
    (split16ChoiceWord x)[1]? = some (split16SecondOn.testBit x.val.toNat) ∧
    (split16ChoiceWord x)[2]? = some (split16ThirdOn.testBit x.val.toNat) :=
  greedyWord_bits split16[0]! split16[1]! split16[2]! (split16.drop 3) 255#16 x.val
    (routes_of_binaryReachable_eq split16Checked x.property)

end Rubik.Cube.Slotnet61
