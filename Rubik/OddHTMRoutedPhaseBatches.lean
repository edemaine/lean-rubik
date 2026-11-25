module

public import Rubik.OddHTMRoutedPhaseSeed
import Mathlib.Tactic

/-! Verify saved row batches independently and look them up by corner rank. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

/-- Decode a list of positions in a paired corner row from nineteen-bit fields. -/
def decodePositions : Nat → Nat → Nat
  | 0, _ => 0
  | count + 1, code =>
    (1 <<< (code % 524288)) ||| decodePositions count (code >>> 19)

theorem checkedBatch_sound {radius : Nat} {prior : Fin 40320 → Nat} {rows : List RecordedRow}
    (sound : ∀ c, RowSound radius c (prior c)) (checked : rows.all (fun r => r.check prior) = true)
    (c : Fin 40320) : RowSound (radius + 1) c (savedLayer rows c) :=
  savedLayer_sound (fun r hr => RecordedRow.sound sound (List.all_eq_true.mp checked r hr)) c

/-- Route a lookup to the batch for the requested corner interval. -/
def chooseBatch (cut : Nat) (low high : Fin 40320 → Nat) (c : Fin 40320) : Nat :=
  if c.val < cut then low c else high c

theorem chooseBatch_sound {radius cut : Nat} {low high : Fin 40320 → Nat}
    (hl : ∀ c, RowSound radius c (low c)) (hh : ∀ c, RowSound radius c (high c))
    (c : Fin 40320) : RowSound radius c (chooseBatch cut low high c) := by
  unfold chooseBatch
  split
  · exact hl c
  · exact hh c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
