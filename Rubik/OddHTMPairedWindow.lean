module

public import Rubik.OddHTMPairedRowReader
import Mathlib.Tactic

/-! Keep each layer in paired storage. Entry depths and radii are shared with
the legacy window format. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap

structure Window where
  raw : PackedLayerWindow

def legacyLayer (layer : PackedEntryLayer) : PackedEntryLayer :=
  { layer with bitmap := toLegacy layer.bitmap }

def Window.toLegacy (window : Window) : PackedLayerWindow :=
  ⟨legacyLayer window.raw.main, window.raw.lower.map legacyLayer⟩

theorem Window.legacy_layers (window : Window) :
    window.toLegacy.layers = window.raw.layers.map legacyLayer := rfl

def buildWindow (budget start n : Nat) : Window :=
  ⟨n.fold (fun _ _ prior =>
    let bytes := gatherRows phaseTwoRowPulls prior.main.bitmap
    let radius := prior.main.radius + 1
    ⟨⟨budget - radius, radius, bytes⟩, prior.layers⟩)
    ⟨⟨budget - start, start, layer start⟩, []⟩⟩

private theorem buildWindow_state (budget start n : Nat) :
    (buildWindow budget start n).raw.main.bitmap = (windowState budget start n).1 ∧
      (buildWindow budget start n).toLegacy = (windowState budget start n).2 := by
  induction n with
  | zero => simp [buildWindow, windowState, Window.toLegacy, legacyLayer]
  | succ n ih =>
    let prior := buildWindow budget start n
    let old := windowState budget start n
    have hb : prior.raw.main.bitmap = old.1 := ih.1
    have hw : prior.toLegacy = old.2 := ih.2
    have hr : prior.raw.main.radius = old.2.main.radius := calc
      prior.raw.main.radius = prior.toLegacy.main.radius := rfl
      _ = old.2.main.radius := congrArg (fun out : PackedLayerWindow => out.main.radius) hw
    have hl : prior.raw.layers.map legacyLayer = old.2.layers := by
      rw [← Window.legacy_layers, hw]
    simp only [buildWindow, windowState, Nat.fold_succ]
    change gatherRows phaseTwoRowPulls prior.raw.main.bitmap = gatherRows phaseTwoRowPulls old.1 ∧
      (⟨legacyLayer ⟨budget - (prior.raw.main.radius + 1), prior.raw.main.radius + 1,
        gatherRows phaseTwoRowPulls prior.raw.main.bitmap⟩, prior.raw.layers.map legacyLayer⟩ :
        PackedLayerWindow) =
        ⟨⟨budget - (old.2.main.radius + 1), old.2.main.radius + 1,
          toLegacy (gatherRows phaseTwoRowPulls old.1)⟩, old.2.layers⟩
    rw [hb, hr, hl]
    exact ⟨rfl, rfl⟩

theorem buildWindow_toLegacy (budget start n : Nat) :
    (buildWindow budget start n).toLegacy = window budget start n :=
  (buildWindow_state budget start n).2

end Rubik.Cube.Odd.HTM.PairedBitmap
