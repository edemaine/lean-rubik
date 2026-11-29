module

public import Rubik.NetworkBitmapCard
public import Rubik.Slotnet61Routing
import Mathlib.Tactic

/-! Prefer the default options at the start of the two binary splits.
The exceptional masks are counted directly from the packed backward sets. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Network TwoOptionNetwork

/-- The bitmaps for the four fixed prefixes of the 24-wire split. -/
def split24Prefix (first second : Bool) : Nat :=
  stagePreimageBitmap (split24[0]! first)
    (stagePreimageBitmap (split24[1]! second)
      (binaryReachable (split24.drop 2) 255#24))

/-- The bitmaps for the two fixed prefixes of the 16-wire split. -/
def split16Prefix (first : Bool) : Nat :=
  stagePreimageBitmap (split16[0]! first)
    (binaryReachable (split16.drop 1) 255#16)

def subtractBitmap (bits other : Nat) : Nat :=
  bits ^^^ (bits &&& other)

private theorem subtractBitmap_testBit (bits other index : Nat) :
    (subtractBitmap bits other).testBit index =
      (bits.testBit index && !other.testBit index) := by
  simp only [subtractBitmap, Nat.testBit_xor, Nat.testBit_and]
  cases bits.testBit index <;> cases other.testBit index <;> rfl

/-- Nondefault first choices, preferring the second stage's default even if
it requires changing the first stage. -/
def split24FirstOn : Nat :=
  let offOff := split24Prefix false false
  let onOff := split24Prefix true false
  let offOn := split24Prefix false true
  let onOn := split24Prefix true true
  subtractBitmap onOff offOff ||| subtractBitmap onOn (offOff ||| onOff ||| offOn)

/-- Nondefault second choices are only used when both prefixes ending off fail. -/
def split24SecondOn : Nat :=
  subtractBitmap (split24Prefix false true ||| split24Prefix true true)
    (split24Prefix false false ||| split24Prefix true false)

/-- Nondefault first choices for the 16-wire split. -/
def split16FirstOn : Nat :=
  subtractBitmap (split16Prefix true) (split16Prefix false)

private theorem split24Prefix_testBit (a b : Bool) (x : BitVec 24) :
    (split24Prefix a b).testBit x.toNat = true ↔
      Routes ((split24.drop 2).map fun stage c => Rubik.eval bitSwap (stage c))
        (Rubik.eval bitSwap (split24[1]! b) (Rubik.eval bitSwap (split24[0]! a) x))
        255#24 := by
  simp only [split24Prefix, stagePreimageBitmap_testBit, binaryReachable_testBit]

private theorem split16Prefix_testBit (a : Bool) (x : BitVec 16) :
    (split16Prefix a).testBit x.toNat = true ↔
      Routes ((split16.drop 1).map fun stage c => Rubik.eval bitSwap (stage c))
        (Rubik.eval bitSwap (split16[0]! a) x) 255#16 := by
  simp only [split16Prefix, stagePreimageBitmap_testBit, binaryReachable_testBit]

/-- The two marked choices leave an input that the remaining 22 stages route. -/
theorem split24_route_after_rare_choices (x : BitVec 24) (hx : x.cpop.toNat = 8) :
    let a := split24FirstOn.testBit x.toNat
    let b := split24SecondOn.testBit x.toNat
    Routes ((split24.drop 2).map fun stage c => Rubik.eval bitSwap (stage c))
      (Rubik.eval bitSwap (split24[1]! b) (Rubik.eval bitSwap (split24[0]! a) x)) 255#24 := by
  obtain ⟨a, b, h⟩ := routes_of_binaryReachable_eq split24Checked hx
  have hsome := (split24Prefix_testBit a b x).mpr h
  clear h
  apply (split24Prefix_testBit _ _ x).mp
  simp only [split24FirstOn, split24SecondOn, subtractBitmap_testBit, Nat.testBit_or]
  cases a <;> cases b <;>
    cases h₀₀ : (split24Prefix false false).testBit x.toNat <;>
    cases h₁₀ : (split24Prefix true false).testBit x.toNat <;>
    cases h₀₁ : (split24Prefix false true).testBit x.toNat <;>
    cases h₁₁ : (split24Prefix true true).testBit x.toNat <;>
    simp_all

/-- The marked first choice leaves an input that the remaining 15 stages route. -/
theorem split16_route_after_rare_choice (x : BitVec 16) (hx : x.cpop.toNat = 8) :
    Routes ((split16.drop 1).map fun stage c => Rubik.eval bitSwap (stage c))
      (Rubik.eval bitSwap (split16[0]! (split16FirstOn.testBit x.toNat)) x) 255#16 := by
  obtain ⟨a, h⟩ := routes_of_binaryReachable_eq split16Checked hx
  have hsome := (split16Prefix_testBit a x).mpr h
  clear h
  apply (split16Prefix_testBit _ x).mp
  simp only [split16FirstOn, subtractBitmap_testBit]
  cases a <;> cases h₀ : (split16Prefix false).testBit x.toNat <;>
    cases h₁ : (split16Prefix true).testBit x.toNat <;>
    simp_all

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem split24_first_on_card : bitmapCard 24 split24FirstOn = 10511 := by
  decide +kernel

theorem split24_second_on_card : bitmapCard 24 split24SecondOn = 483 := by
  decide +kernel

theorem split16_first_on_card : bitmapCard 16 split16FirstOn = 722 := by
  decide +kernel

end Rubik.Cube.Slotnet61
