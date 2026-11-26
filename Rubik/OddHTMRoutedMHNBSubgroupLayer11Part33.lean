module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_33 : List RawMixedReplayRow := [
  ⟨⟨2248, 0, []⟩, ⟨2248, #v[((Nat.shiftLeft 1 1019) ||| (Nat.shiftLeft 1 39771)), ((Nat.shiftLeft 1 16561)), 0, 0, 0, ((Nat.shiftLeft 1 35117)), ((Nat.shiftLeft 1 7505)), 0, ((Nat.shiftLeft 1 39771)), ((Nat.shiftLeft 1 16561)), 0, 0, 0, 0, 0, (decodePositions 4 0x8182085f0072c80ae5), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16561)), 0, 0], [⟨(some 0), 4375, 7, true, 2996⟩, ⟨(some 1), 17608, 7, true, 7408⟩, ⟨(some 9), 31288, 3, false, 13727⟩], 0x10000000000000000c00000000000000010040000120000000000001404⟩, 0⟩,
  ⟨⟨2263, 0, []⟩, ⟨2263, #v[0, ((Nat.shiftLeft 1 15703) ||| (Nat.shiftLeft 1 27394) ||| (Nat.shiftLeft 1 36805)), ((Nat.shiftLeft 1 19036) ||| (Nat.shiftLeft 1 27003)), 0, 0, 0, ((Nat.shiftLeft 1 5331)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36805)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 4360, 7, true, 1467⟩, ⟨(some 1), 17623, 3, true, 7772⟩, ⟨(some 8), 2189, 0, true, 1467⟩, ⟨(some 9), 31303, 6, true, 7772⟩], 0x100000000000000000000000000000100000000180203000⟩, 0⟩,
  ⟨⟨2275, 0, []⟩, ⟨2275, #v[0, 0, ((Nat.shiftLeft 1 26843)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17635, 12, false, 2721⟩], 0x1000000⟩, 0⟩,
  ⟨⟨2281, 0, []⟩, ⟨2281, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24339)), 0, 0, ((Nat.shiftLeft 1 34392)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 2232, 0, false, 2232⟩, ⟨(some 7), 5167, 0, false, 5167⟩], 0x1000000100000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2291, 0, []⟩, ⟨2291, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 38141)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25847) ||| (Nat.shiftLeft 1 34932)), 0, 0, ((Nat.shiftLeft 1 27895)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4455, 10, false, 1966⟩, ⟨(some 1), 17435, 14, false, 7019⟩], 0x400000006000000000000000000000200000000000⟩, 0⟩,
  ⟨⟨2301, 0, []⟩, ⟨2301, #v[0, ((Nat.shiftLeft 1 33940)), 0, 0, ((Nat.shiftLeft 1 66) ||| (Nat.shiftLeft 1 33940)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 66)), 0, 0], [⟨(some 0), 4441, 3, false, 145⟩, ⟨(some 2), 2248, 0, false, 2248⟩], 0x10000000000000000000000000000000000000000000000a00000004000⟩, 0⟩,
  ⟨⟨2331, 0, []⟩, ⟨2331, #v[((Nat.shiftLeft 1 10477)), 0, ((Nat.shiftLeft 1 26152)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1848)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38963)), 0, 0], [⟨(some 0), 4531, 12, false, 1411⟩, ⟨(some 1), 17457, 9, true, 6093⟩], 0x20000000000000000000001000000000000000000000000000001000002⟩, 0⟩,
  ⟨⟨2353, 0, []⟩, ⟨2353, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6180)), 0, 0], [⟨(some 0), 4509, 10, true, 2097⟩], 0x10000000000000000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_33_checked : mhnbReplayRows11_33.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_33_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_33 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_33_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
