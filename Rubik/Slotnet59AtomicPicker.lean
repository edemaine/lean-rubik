module

public import Rubik.Slotnet59PackedReplay
import Mathlib.Tactic

/-! A whole stage is a short list of wire transpositions. Compose checked
row shuffles for each transposition instead of storing a diagram per stage
and per row. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open Network PackedBitPerm

/-- An abstract stage whose two options are the same wire transposition. -/
def swapStage (pair : Fin 24 × Fin 24) : OneTurnStage :=
  ⟨firstStage.column, [], [], [[pair.1, pair.2]], [[pair.1, pair.2]]⟩

theorem binaryOption_swapStage (pair : Fin 24 × Fin 24) :
    binaryOption (swapStage pair) false = bitSwap pair := by
  simp [binaryOption, optionSwaps, swapStage, OneTurnStage.cycleSwaps, eval]

def followSwaps (x : BitVec 24) : List (Fin 24 × Fin 24) → BitVec 24
  | [] => x
  | u :: rest => followSwaps (bitSwap u x) rest

theorem followSwaps_eval (x : BitVec 24) (swaps : List (Fin 24 × Fin 24)) :
    followSwaps x swaps = eval bitSwap swaps x := by
  induction swaps generalizing x with
  | nil => rfl
  | cons u rest ih =>
    rw [followSwaps, ih, eval_cons, Equiv.Perm.mul_apply]

private theorem bitSwap_cpop (u : Fin 24 × Fin 24) (a : BitVec 24) :
    (bitSwap u a).cpop.toNat = a.cpop.toNat := by
  simpa only [binaryOption_swapStage] using binaryOption_cpop (swapStage u) false a

private theorem bitSwap_disjoint (u : Fin 24 × Fin 24) (a b : BitVec 24) (h : a &&& b = 0) :
    bitSwap u a &&& bitSwap u b = 0 := by
  simpa only [binaryOption_swapStage] using binaryOption_disjoint (swapStage u) false a b h

theorem followSwaps_cpop (a : BitVec 24) (swaps : List (Fin 24 × Fin 24)) :
    (followSwaps a swaps).cpop.toNat = a.cpop.toNat := by
  induction swaps generalizing a with
  | nil => rfl
  | cons u rest ih => rw [followSwaps, ih, bitSwap_cpop]

/-- Read the row diagrams along the first-mask trajectory of the option. -/
def gatherSwaps (picker : SwitchPicker) (a : BitVec 24) :
    List (Fin 24 × Fin 24) → Option (List Layer)
  | [] => some []
  | u :: rest => do
    let first ← picker.pick (swapStage u) false a
    let tail ← gatherSwaps picker (bitSwap u a) rest
    return first ++ tail

theorem gatherSwaps_sound (picker : SwitchPicker) (swaps : List (Fin 24 × Fin 24))
    (a b : BitVec 24) (ha : a.cpop.toNat = 8) (hb : b.cpop.toNat = 8) (hab : a &&& b = 0)
    (layers : List Layer) (h : gatherSwaps picker a swaps = some layers) (bitmap : Nat) :
    (PackedBitPerm.apply layers bitmap).testBit (columnOrdinal a ha b) =
      bitmap.testBit (columnOrdinal (followSwaps a swaps)
        ((followSwaps_cpop a swaps).trans ha) (followSwaps b swaps)) := by
  induction swaps generalizing a b layers with
  | nil =>
    change some [] = some layers at h
    cases Option.some.inj h
    rfl
  | cons u rest ih =>
    cases hf : picker.pick (swapStage u) false a with
    | none => simp [gatherSwaps, hf] at h
    | some first =>
      cases ht : gatherSwaps picker (bitSwap u a) rest with
      | none => simp [gatherSwaps, hf, ht] at h
      | some tail =>
        have heq : first ++ tail = layers := by simpa [gatherSwaps, hf, ht] using h
        subst layers
        rw [apply_append]
        have he := picker.sound (swapStage u) false a b ha hb hab first hf
          (PackedBitPerm.apply tail bitmap)
        simp only [binaryOption_swapStage] at he
        rw [he]
        exact ih (bitSwap u a) (bitSwap u b) ((bitSwap_cpop u a).trans ha)
          ((bitSwap_cpop u b).trans hb) (bitSwap_disjoint u a b hab) tail ht

/-- Upgrade a lookup of transposition diagrams into a lookup for stage options. -/
def atomicPicker (picker : SwitchPicker) : SwitchPicker where
  pick := fun t b a => gatherSwaps picker a (optionSwaps t b)
  sound := by
    intro t choice a b ha hb hab layers h bits
    have he := gatherSwaps_sound picker (optionSwaps t choice) a b ha hb hab layers h bits
    simpa only [followSwaps_eval, binaryOption] using he

end Rubik.Cube.Slotnet59
