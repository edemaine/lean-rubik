module

public import Rubik.OddHTMRowBitmap

/-! Shared types for consecutive phase-two layers with entry budgets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

structure PackedEntryLayer where
  entryDepth : Nat
  radius : Nat
  bitmap : ByteArray

def PackedEntryLayer.valid (budget : Nat) (layer : PackedEntryLayer) : Prop :=
  RowSound 1 layer.radius layer.bitmap ∧ layer.entryDepth + layer.radius ≤ budget

structure PackedLayerWindow where
  main : PackedEntryLayer
  lower : List PackedEntryLayer

def PackedLayerWindow.layers (window : PackedLayerWindow) : List PackedEntryLayer :=
  window.main :: window.lower

end Rubik.Cube.Odd.HTM
