module

public import Rubik.OddHTMRoutedMDMLMLayer4
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows5_5 : List RawMixedReplayRow := [
  ⟨⟨20108, 0, []⟩,
    ⟨20108, rawLanesWithFallback 20108 0 #v[0, 0, (decodePositions 4 0x82780f7d41ef88170c), 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 16 0xfb4e1555c1adf82fef05ebe0b9bc16b382d3705a1e0b42c1557827600339e01680000300001), 0, 0, 0, (decodePositions 6 0x209e03df207bc40ec900b86002e4), 0, 0, (decodePositions 4 0x82780f7d41ef88170c), 0, 0, 0, 0, 0], [⟨(some 0), 17592, 6, false, 2252⟩, ⟨(some 1), 4388, 7, false, 2252⟩, ⟨(some 2), 11705, 0, false, 11705⟩, ⟨(some 3), 31026, 8, false, 19682⟩, ⟨(some 4), 39417, 9, false, 19833⟩, ⟨(some 8), 25820, 1, false, 2252⟩, ⟨(some 9), 20088, 5, false, 2252⟩], 0x18180000002c0000000007c000000000000000000000181800000⟩,
    0⟩,
  ⟨⟨28032, 0, []⟩,
    ⟨28032, rawLanesWithFallback 28032 0 #v[((Nat.shiftLeft 1 5176)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5176)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5176)), 0, 0, 0, ((Nat.shiftLeft 1 7) ||| (Nat.shiftLeft 1 11520) ||| (Nat.shiftLeft 1 11527)), 0, 0, 0], [⟨none, 28032, 0, false, 28032⟩], 0x10000000000100000000000000000000000020000000000000000001⟩,
    0⟩,
  ⟨⟨29424, 0, []⟩,
    ⟨29424, rawLanesWithFallback 29424 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9640) ||| (Nat.shiftLeft 1 28288)), 0, 0, ((Nat.shiftLeft 1 9640) ||| (Nat.shiftLeft 1 28288)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9640) ||| (Nat.shiftLeft 1 28288)), 0, 0, ((Nat.shiftLeft 1 9640) ||| (Nat.shiftLeft 1 28288)), 0], [⟨(some 2), 29665, 9, false, 9294⟩, ⟨(some 4), 26442, 6, false, 9294⟩, ⟨(some 5), 9294, 0, false, 9294⟩, ⟨(some 7), 24386, 10, false, 9294⟩], 0x480000000900000000000000090000000120000000000000000000000000000⟩,
    0⟩,
  ⟨⟨39264, 0, []⟩,
    ⟨39264, rawLanesWithFallback 39264 0 #v[0, (decodePositions 4 0x12e3a251843a4e86161), 0, 0, (decodePositions 4 0x12e3a20f943a4c86161), 0, (decodePositions 4 0x12e3220f943a4c871e5), 0, 0, 0, 0, (decodePositions 11 0x1d2743a4c8745c0e8a01d05039d4071e50dde818ee012ea01228), (decodePositions 4 0x12e32251843a4e871e5), 0, 0, (decodePositions 11 0x272d04b9e0971d12e3225c004ad209538128c222f60107a00d48), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 23636, 2, false, 8791⟩, ⟨(some 1), 39284, 4, false, 8791⟩, ⟨(some 2), 19833, 0, false, 19833⟩, ⟨(some 4), 31367, 8, false, 19833⟩, ⟨(some 5), 39417, 9, false, 19833⟩, ⟨(some 7), 39239, 1, false, 19833⟩, ⟨(some 8), 8791, 0, false, 8791⟩, ⟨(some 9), 40015, 1, false, 8791⟩], 0x24c0000040609c000000000018100020600000301000⟩,
    0⟩
]

theorem mdmlmPhaseRows5_5_checked : mdmlmPhaseRows5_5.all (fun row => row.check mdmlmPhaseLayer4) = true := by
  decide +kernel

theorem mdmlmPhaseRows5_5_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows5_5 c).Sound 5 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer4_sound mdmlmPhaseRows5_5_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
