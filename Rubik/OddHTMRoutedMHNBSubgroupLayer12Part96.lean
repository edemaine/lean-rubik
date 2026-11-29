module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_96 : List RawMixedReplayRow := [
  ⟨⟨5951, 0, []⟩, ⟨5951, #v[0, 0, 0, (decodePositions 4 0x12f760f12c172e002a6), 0, ((Nat.shiftLeft 1 936) ||| (Nat.shiftLeft 1 11868)), 0, 0, ((Nat.shiftLeft 1 15528) ||| (Nat.shiftLeft 1 38819) ||| (Nat.shiftLeft 1 38843)), 0, 0, 0, 0, ((Nat.shiftLeft 1 11868)), ((Nat.shiftLeft 1 678) ||| (Nat.shiftLeft 1 11868) ||| (Nat.shiftLeft 1 38843)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11868) ||| (Nat.shiftLeft 1 38819)), 0], [⟨(some 0), 5956, 4, true, 1384⟩, ⟨(some 1), 10151, 2, true, 1384⟩, ⟨(some 8), 36367, 1, true, 1375⟩, ⟨(some 9), 7386, 5, true, 1375⟩], 0x18000000000000000000080a00000000000004060000030000040c00000000⟩, 0⟩,
  ⟨⟨5968, 0, []⟩, ⟨5968, #v[0, ((Nat.shiftLeft 1 4922)), ((Nat.shiftLeft 1 7234) ||| (Nat.shiftLeft 1 7380) ||| (Nat.shiftLeft 1 35758)), 0, ((Nat.shiftLeft 1 7234) ||| (Nat.shiftLeft 1 17733) ||| (Nat.shiftLeft 1 35758)), 0, 0, 0, 0, ((Nat.shiftLeft 1 17598) ||| (Nat.shiftLeft 1 32170) ||| (Nat.shiftLeft 1 33745)), 0, ((Nat.shiftLeft 1 1533) ||| (Nat.shiftLeft 1 4922) ||| (Nat.shiftLeft 1 9371)), ((Nat.shiftLeft 1 4922) ||| (Nat.shiftLeft 1 7234)), 0, 0, ((Nat.shiftLeft 1 7234)), 0, (decodePositions 4 0xfa64112f80e210133a), ((Nat.shiftLeft 1 4922) ||| (Nat.shiftLeft 1 17598) ||| (Nat.shiftLeft 1 24026)), 0, 0, ((Nat.shiftLeft 1 8408) ||| (Nat.shiftLeft 1 16621) ||| (Nat.shiftLeft 1 20402)), 0, ((Nat.shiftLeft 1 8408))], [⟨(some 0), 5935, 5, true, 5231⟩, ⟨(some 1), 10168, 2, true, 1816⟩, ⟨(some 2), 8752, 7, false, 2002⟩, ⟨(some 4), 7197, 10, true, 7019⟩, ⟨(some 7), 26129, 1, true, 6425⟩, ⟨(some 8), 36451, 10, true, 6799⟩, ⟨(some 9), 7360, 13, false, 5968⟩], 0x200001140000004308400001000000100010000840000000000040a00182080000⟩, 0⟩,
  ⟨⟨5969, 0, []⟩, ⟨5969, #v[0, ((Nat.shiftLeft 1 25206)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39952)), 0, 0, ((Nat.shiftLeft 1 22642)), 0, 0, 0, 0, ((Nat.shiftLeft 1 17387)), ((Nat.shiftLeft 1 30085)), ((Nat.shiftLeft 1 19552)), ((Nat.shiftLeft 1 19552)), 0, 0, 0], [⟨(some 1), 10169, 11, true, 1821⟩, ⟨(some 8), 36450, 4, false, 9270⟩], 0x40088010000000000000004000001000000000000000000000100000⟩, 0⟩,
  ⟨⟨5972, 0, []⟩, ⟨5972, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19091)), 0, 0, 0], [⟨(some 5), 934, 0, false, 934⟩], 0x400000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5973, 0, []⟩, ⟨5973, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24151)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36869)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24151)), 0, 0], [⟨(some 0), 5929, 8, false, 2289⟩, ⟨(some 1), 10173, 2, false, 1432⟩], 0x10000000000000000800000000000000010000000000000000000000000⟩, 0⟩,
  ⟨⟨5997, 0, []⟩, ⟨5997, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 477)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36906)), 0, 0, ((Nat.shiftLeft 1 1559) ||| (Nat.shiftLeft 1 26147)), 0], [⟨(some 0), 5905, 3, false, 3023⟩, ⟨(some 8), 36429, 6, false, 6783⟩, ⟨(some 9), 7431, 15, false, 7167⟩], 0x1000000004000000000000000800000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6035, 0, []⟩, ⟨6035, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35392)), 0, 0, 0, ((Nat.shiftLeft 1 34719)), 0, 0, 0, 0], [⟨(some 8), 36359, 9, false, 6287⟩, ⟨(some 9), 7282, 13, false, 2355⟩], 0x8000000000040000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6039, 0, []⟩, ⟨6039, #v[0, 0, ((Nat.shiftLeft 1 18694)), 0, ((Nat.shiftLeft 1 37117)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 5 0x94f0121fa235d843dd81635), 0, ((Nat.shiftLeft 1 12223)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 6467, 11, true, 6035⟩, ⟨(some 1), 10335, 11, false, 1499⟩, ⟨(some 9), 7275, 13, false, 2362⟩], 0x100080c00000000000000000000000000040000100000000⟩, 0⟩
]

private theorem mhnbReplayRows12_96_checked : mhnbReplayRows12_96.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_96_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_96 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_96_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
