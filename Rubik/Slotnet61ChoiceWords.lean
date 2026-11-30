module

public import Rubik.Slotnet61RareRates
import Mathlib.Tactic

/-! Select a route from the binary mask alone. This keeps the other colors
available for the smaller split without biasing the choice word. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Network TwoOptionNetwork

/-- The wire swaps selected by a stagewise choice word. -/
def chosenSwaps {n : ℕ} (stages : List (SwapOptions n)) (bits : List Bool) :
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

noncomputable section

/-- The first two choices are the kernel-checked rare options, followed by
a route chosen from the same binary input mask. -/
def split24ChoiceWord (x : EightMask 24) : List Bool :=
  let a := split24FirstOn.testBit x.val.toNat
  let b := split24SecondOn.testBit x.val.toNat
  let init := eval bitSwap (split24[1]! b) (eval bitSwap (split24[0]! a) x.val)
  a :: b :: Classical.choose (exists_choice_word bitSwap (split24.drop 2) init 255#24
    (split24_route_after_rare_choices x.val x.property))

/-- The first choice is the kernel-checked rare option. -/
def split16ChoiceWord (x : EightMask 16) : List Bool :=
  let a := split16FirstOn.testBit x.val.toNat
  let init := eval bitSwap (split16[0]! a) x.val
  a :: Classical.choose (exists_choice_word bitSwap (split16.drop 1) init 255#16
    (split16_route_after_rare_choice x.val x.property))

theorem split24ChoiceWord_routes (x : EightMask 24) :
    eval bitSwap (chosenSwaps split24 (split24ChoiceWord x)) x.val = 255#24 := by
  let a := split24FirstOn.testBit x.val.toNat
  let b := split24SecondOn.testBit x.val.toNat
  let init := eval bitSwap (split24[1]! b) (eval bitSwap (split24[0]! a) x.val)
  have h := Classical.choose_spec (exists_choice_word bitSwap (split24.drop 2) init 255#24
    (split24_route_after_rare_choices x.val x.property))
  change eval bitSwap (chosenSwaps (split24[0]! :: split24[1]! :: split24.drop 2)
    (a :: b :: _)) x.val = 255#24
  simp only [eval_chosenSwaps_cons]
  exact h.2

theorem split16ChoiceWord_routes (x : EightMask 16) :
    eval bitSwap (chosenSwaps split16 (split16ChoiceWord x)) x.val = 255#16 := by
  let a := split16FirstOn.testBit x.val.toNat
  let init := eval bitSwap (split16[0]! a) x.val
  have h := Classical.choose_spec (exists_choice_word bitSwap (split16.drop 1) init 255#16
    (split16_route_after_rare_choice x.val x.property))
  change eval bitSwap (chosenSwaps (split16[0]! :: split16.drop 1)
    (a :: _)) x.val = 255#16
  simp only [eval_chosenSwaps_cons]
  exact h.2

theorem split24ChoiceWord_length (x : EightMask 24) :
    (split24ChoiceWord x).length = split24.length := by
  let a := split24FirstOn.testBit x.val.toNat
  let b := split24SecondOn.testBit x.val.toNat
  let init := eval bitSwap (split24[1]! b) (eval bitSwap (split24[0]! a) x.val)
  have h := Classical.choose_spec (exists_choice_word bitSwap (split24.drop 2) init 255#24
    (split24_route_after_rare_choices x.val x.property))
  change (a :: b :: _).length = split24.length
  rw [List.length_cons, List.length_cons, h.1]
  rfl

theorem split16ChoiceWord_length (x : EightMask 16) :
    (split16ChoiceWord x).length = split16.length := by
  let a := split16FirstOn.testBit x.val.toNat
  let init := eval bitSwap (split16[0]! a) x.val
  have h := Classical.choose_spec (exists_choice_word bitSwap (split16.drop 1) init 255#16
    (split16_route_after_rare_choice x.val x.property))
  change (a :: _).length = split16.length
  rw [List.length_cons, h.1]
  rfl

end

end Rubik.Cube.Slotnet61
