module

public import Rubik.OddHTMRoutedMDMLMLayer3
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows4_2 : List RawMixedReplayRow := [
  ⟨⟨13708, 0, []⟩,
    ⟨13708, rawLanesWithFallback 13708 0 #v[0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x102581d27039a800138), 0, 0, ((Nat.shiftLeft 1 29852)), 0, 0, ((Nat.shiftLeft 1 33068)), 0, 0, (decodePositions 4 0x102581d27039a800138), 0, 0, ((Nat.shiftLeft 1 29852)), 0, 0, ((Nat.shiftLeft 1 33068)), 0], [⟨(some 0), 13079, 2, false, 8152⟩, ⟨(some 1), 8800, 4, false, 8152⟩, ⟨(some 2), 35079, 9, false, 13979⟩, ⟨(some 4), 16005, 6, false, 13979⟩, ⟨(some 5), 13979, 0, false, 13979⟩, ⟨(some 7), 14249, 10, false, 13979⟩, ⟨(some 8), 13713, 5, false, 8152⟩, ⟨(some 9), 22888, 1, false, 8152⟩], 0x800000000040000024800000200000000010000002440000000000000000000⟩,
    0⟩,
  ⟨⟨13979, 0, []⟩,
    ⟨13979, rawLanesWithFallback 13979 0 #v[0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xe7b81cd640b26001d1), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24076) ||| (Nat.shiftLeft 1 29988)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 13647, 12, true, 6405⟩, ⟨(some 3), 37023, 8, false, 13979⟩, ⟨(some 4), 16148, 0, false, 16148⟩, ⟨(some 6), 14249, 10, false, 13979⟩], 0x3000000000000000000000001440000000000000000000⟩,
    0⟩,
  ⟨⟨14128, 0, []⟩,
    ⟨14128, rawLanesWithFallback 14128 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29536) ||| (Nat.shiftLeft 1 30044)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5556) ||| (Nat.shiftLeft 1 32863)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 13495, 12, true, 6987⟩, ⟨(some 5), 14249, 10, false, 13979⟩, ⟨(some 7), 13979, 0, false, 13979⟩, ⟨(some 8), 13904, 1, true, 6987⟩], 0x30000000000000000000000000840000000000000000000⟩,
    0⟩,
  ⟨⟨15860, 0, []⟩,
    ⟨15860, rawLanesWithFallback 15860 0 #v[((Nat.shiftLeft 1 15856)), 0, 0, 0, 0, 0, 0, (decodePositions 7 0x1ff3c2f678406f07f5e0b41c0a1780007), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15840) ||| (Nat.shiftLeft 1 15856)), 0, 0, 0, 0, 0, 0, 0], [⟨none, 15860, 0, false, 15860⟩, ⟨(some 2), 14249, 10, false, 13979⟩, ⟨(some 3), 35252, 1, false, 16148⟩, ⟨(some 4), 36953, 2, false, 13979⟩, ⟨(some 5), 16005, 6, false, 13979⟩, ⟨(some 7), 16269, 14, false, 13979⟩, ⟨(some 8), 26588, 1, false, 17612⟩], 0x1000000000000000000000006f20000000000000000200⟩,
    0⟩,
  ⟨⟨16148, 0, []⟩,
    ⟨16148, rawLanesWithFallback 16148 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24079) ||| (Nat.shiftLeft 1 32911)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24079) ||| (Nat.shiftLeft 1 32911)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 13979, 0, false, 13979⟩, ⟨(some 4), 37023, 8, false, 13979⟩, ⟨(some 5), 16269, 14, false, 13979⟩, ⟨(some 7), 16005, 6, false, 13979⟩], 0x2800000000000000000000002800000000000000000000⟩,
    0⟩,
  ⟨⟨17882, 0, []⟩,
    ⟨17882, rawLanesWithFallback 17882 0 #v[0, 0, 0, ((Nat.shiftLeft 1 5891)), 0, ((Nat.shiftLeft 1 16695)), 0, 0, ((Nat.shiftLeft 1 5891)), (decodePositions 4 0x4fc60656c0b4580353), ((Nat.shiftLeft 1 5891)), 0, 0, ((Nat.shiftLeft 1 5891)), ((Nat.shiftLeft 1 16695)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16695)), 0, 0, ((Nat.shiftLeft 1 16695)), (decodePositions 4 0x817e0ee5c151f80627)], [⟨(some 0), 19698, 12, false, 1386⟩, ⟨(some 1), 2780, 10, false, 1386⟩, ⟨(some 3), 32474, 9, false, 1050⟩, ⟨(some 6), 15770, 8, false, 1050⟩, ⟨(some 8), 27668, 1, false, 16532⟩, ⟨(some 9), 16532, 0, false, 16532⟩], 0x40c800000001000000000000004200000000202034000000010000002000000000⟩,
    0⟩,
  ⟨⟨19682, 0, []⟩,
    ⟨19682, rawLanesWithFallback 19682 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x5b040b5ec13f080621), 0, 0, 0, (decodePositions 4 0x818e0f9ac1f3301697), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 17898, 12, true, 1386⟩, ⟨(some 1), 4580, 10, true, 1386⟩, ⟨(some 8), 25490, 9, true, 1386⟩, ⟨(some 9), 19514, 8, true, 1386⟩], 0xc0c00000000c0c000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨19833, 0, []⟩,
    ⟨19833, rawLanesWithFallback 19833 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 8 0xa9620d9a4175982e5a05c8a0b9001450806e1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 17868, 12, false, 2587⟩, ⟨(some 1), 4724, 10, false, 2587⟩, ⟨(some 5), 20108, 0, false, 20108⟩, ⟨(some 8), 25347, 11, false, 2587⟩, ⟨(some 9), 19849, 8, false, 2587⟩], 0xc8c000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨28032, 0, []⟩,
    ⟨28032, rawLanesWithFallback 28032 0 #v[((Nat.shiftLeft 1 5176)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5176)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5176)), 0, 0, 0, ((Nat.shiftLeft 1 7) ||| (Nat.shiftLeft 1 11520) ||| (Nat.shiftLeft 1 11527)), 0, 0, 0], [⟨none, 28032, 0, false, 28032⟩, ⟨(some 0), 34868, 2, false, 17612⟩, ⟨(some 8), 17612, 0, false, 17612⟩], 0x2020000000020000000000000000000000000040000000000000000001⟩,
    0⟩
]

theorem mdmlmPhaseRows4_2_checked : mdmlmPhaseRows4_2.all (fun row => row.check mdmlmPhaseLayer3) = true := by
  decide +kernel

theorem mdmlmPhaseRows4_2_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows4_2 c).Sound 4 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer3_sound mdmlmPhaseRows4_2_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
