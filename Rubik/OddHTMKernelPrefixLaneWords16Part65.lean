module

public import Rubik.OddHTMKernelPhaseLaneWordsCompact
public import Rubik.OddHTMRoutedPhaseBatches
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def prefixLaneWordRows16_65 : List SubgroupLaneWordRow := [
  ⟨5207, [
    ⟨(5207, 120, 0), 16, 0x3856440524810f0304ed⟩, ⟨(5207, 120, 1), 16, 0x510cd4412d234e45914d⟩, ⟨(5207, 120, 2), 16, 0x385644b5048114d3114d⟩,
    ⟨(5207, 120, 3), 16, 0x384d0435048114d3114d⟩, ⟨(5207, 120, 5), 16, 0x384d0435300c0e1584ed⟩, ⟨(5207, 120, 6), 16, 0x384d049121684ed3114d⟩,
    ⟨(5207, 120, 7), 16, 0x384d0491100c0e1584ed⟩, ⟨(5207, 120, 8), 16, 0x384d043504810f0304ed⟩, ⟨(5207, 120, 10), 16, 0x384d04912168550304ed⟩,
    ⟨(5207, 120, 11), 16, 0x38564405248114d3114d⟩
  ], #v[0, ((1 <<< 120)), ((1 <<< 120)), 0, ((1 <<< 120)), 0, ((1 <<< 120)), 0, 0, 0, 0, ((1 <<< 120)), ((1 <<< 120)), 0, 0, ((1 <<< 120)), 0, ((1 <<< 120)), ((1 <<< 120)), 0, 0, ((1 <<< 120)), 0, 0]⟩,
  ⟨5215, [
    ⟨(5215, 37346, 0), 16, 0x9827221a430490404cd⟩, ⟨(5215, 37346, 1), 16, 0x982a690c1305a60b570⟩, ⟨(5215, 37346, 2), 16, 0x9827221a4304904b56d⟩,
    ⟨(5215, 37346, 3), 16, 0x982a0a42d33604484cd⟩, ⟨(5215, 37346, 4), 16, 0xae0a82090336014356d⟩, ⟨(5215, 37346, 5), 16, 0x221aa0b504492092410d⟩,
    ⟨(5215, 37346, 6), 16, 0x982a0a2015b6014356d⟩, ⟨(5215, 37346, 7), 16, 0xae07240cd3348b0b570⟩, ⟨(5215, 37346, 8), 16, 0x9827804c45b48b0b570⟩,
    ⟨(5215, 37346, 9), 16, 0x982a690c15c026804d0⟩, ⟨(5215, 37346, 10), 16, 0x98272249058490404cd⟩, ⟨(5215, 37346, 11), 16, 0x982722490584904b56d⟩
  ], #v[((1 <<< 37346)), 0, 0, ((1 <<< 37346)), 0, ((1 <<< 37346)), 0, ((1 <<< 37346)), ((1 <<< 37346)), 0, ((1 <<< 37346)), 0, 0, ((1 <<< 37346)), ((1 <<< 37346)), 0, ((1 <<< 37346)), 0, 0, ((1 <<< 37346)), ((1 <<< 37346)), 0, ((1 <<< 37346)), 0]⟩
]

private theorem prefixLaneWordRows16_65_checked : prefixLaneWordRows16_65.all (SubgroupLaneWordRow.checkCompact 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_65_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_65 c) :=
  savedLaneWordRows_sound_compact prefixLaneWordRows16_65_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
