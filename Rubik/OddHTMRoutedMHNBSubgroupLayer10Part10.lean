module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_10 : List RawMixedReplayRow := [
  ⟨⟨3507, 0, []⟩, ⟨3507, #v[0, 0, 0, ((Nat.shiftLeft 1 2352) ||| (Nat.shiftLeft 1 17105)), ((Nat.shiftLeft 1 4156) ||| (Nat.shiftLeft 1 13010)), 0, ((Nat.shiftLeft 1 14126) ||| (Nat.shiftLeft 1 33557)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37633) ||| (Nat.shiftLeft 1 38984)), ((Nat.shiftLeft 1 2352)), 0, 0, 0], [⟨(some 0), 3955, 10, true, 883⟩, ⟨(some 4), 3405, 0, false, 3405⟩, ⟨(some 5), 20817, 2, true, 1167⟩, ⟨(some 8), 1592, 9, true, 878⟩], 0x204800000000000000000000000000000000008080000204400000000⟩, 0⟩,
  ⟨⟨3624, 0, []⟩, ⟨3624, #v[((Nat.shiftLeft 1 2933) ||| (Nat.shiftLeft 1 35365)), 0, 0, ((Nat.shiftLeft 1 2933)), ((Nat.shiftLeft 1 8205)), ((Nat.shiftLeft 1 9518)), 0, 0, ((Nat.shiftLeft 1 6564) ||| (Nat.shiftLeft 1 26992)), 0, ((Nat.shiftLeft 1 16848)), 0, 0, ((Nat.shiftLeft 1 28229)), ((Nat.shiftLeft 1 37564)), 0, ((Nat.shiftLeft 1 19714) ||| (Nat.shiftLeft 1 37564)), 0, ((Nat.shiftLeft 1 6)), ((Nat.shiftLeft 1 9518)), 0, 0, 0, 0], [⟨(some 2), 4837, 10, false, 883⟩, ⟨(some 4), 883, 0, false, 883⟩, ⟨(some 5), 23816, 6, false, 883⟩, ⟨(some 7), 8726, 9, false, 883⟩], 0x2000200012000008004000000400000400000000404020000000008⟩, 0⟩,
  ⟨⟨3767, 0, []⟩, ⟨3767, #v[((Nat.shiftLeft 1 15499)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 18884, 12, false, 9286⟩], 0x4⟩, 0⟩,
  ⟨⟨3978, 0, []⟩, ⟨3978, #v[0, (decodePositions 4 0x112861217003fb80140), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2342)), 0, ((Nat.shiftLeft 1 15283) ||| (Nat.shiftLeft 1 18940)), ((Nat.shiftLeft 1 2039) ||| (Nat.shiftLeft 1 37013) ||| (Nat.shiftLeft 1 39226)), 0, ((Nat.shiftLeft 1 18118)), 0, (decodePositions 6 0x4c9d080900ffc616d1409120028d), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18940)), 0], [⟨(some 0), 3362, 10, false, 150⟩, ⟨(some 1), 19100, 12, false, 8929⟩, ⟨(some 8), 3781, 0, true, 2587⟩, ⟨(some 9), 34222, 1, true, 2587⟩], 0x10000000000000000000c0c00100000409800002000000000000000000301000⟩, 0⟩,
  ⟨⟨5167, 0, []⟩, ⟨5167, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5619)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5176, 0, false, 5176⟩], 0x2000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5176, 0, []⟩, ⟨5176, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4933)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 8800, 4, false, 8152⟩], 0x40000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5199, 0, []⟩, ⟨5199, #v[0, ((Nat.shiftLeft 1 12257)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12257)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12257)), 0, 0], [⟨(some 2), 5085, 13, true, 2301⟩, ⟨(some 7), 25381, 11, true, 867⟩], 0x800000000000000000000000100000000000000000000000000000004000⟩, 0⟩,
  ⟨⟨5242, 0, []⟩, ⟨5242, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16319)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 5529, 1, false, 3023⟩], 0x800000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_10_checked : mhnbReplayRows10_10.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_10_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_10 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_10_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
