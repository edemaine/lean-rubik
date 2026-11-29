module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_70 : List RawMixedReplayRow := [
  ⟨⟨2219, 0, []⟩, ⟨2219, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38576)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1128)), 0, 0, 0, ((Nat.shiftLeft 1 7302)), 0, 0, 0, ((Nat.shiftLeft 1 15221)), 0, 0], [⟨(some 0), 4407, 13, false, 2219⟩, ⟨(some 1), 17579, 5, true, 7137⟩, ⟨(some 2), 2700, 6, true, 752⟩, ⟨(some 7), 5069, 7, true, 3388⟩], 0x10000000008000000000004000000000000000000100000000000000000⟩, 0⟩,
  ⟨⟨2227, 0, []⟩, ⟨2227, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27805)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9374) ||| (Nat.shiftLeft 1 26926) ||| (Nat.shiftLeft 1 40190)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4395, 10, false, 45⟩, ⟨(some 8), 2161, 13, false, 78⟩, ⟨(some 9), 31267, 15, false, 18983⟩], 0x20200000000000000000004000000000000000000000000⟩, 0⟩,
  ⟨⟨2228, 0, []⟩, ⟨2228, #v[0, ((Nat.shiftLeft 1 40247)), 0, 0, 0, ((Nat.shiftLeft 1 3161) ||| (Nat.shiftLeft 1 8875)), 0, ((Nat.shiftLeft 1 8875)), 0, 0, 0, ((Nat.shiftLeft 1 26070)), 0, ((Nat.shiftLeft 1 3161)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28230))], [⟨(some 0), 4392, 10, false, 90⟩, ⟨(some 2), 2698, 10, true, 2301⟩, ⟨(some 8), 2162, 13, false, 90⟩, ⟨(some 9), 31268, 15, false, 16172⟩], 0x800000000000000000000000000001000400000000004000010100000000004000⟩, 0⟩,
  ⟨⟨2233, 0, []⟩, ⟨2233, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28874) ||| (Nat.shiftLeft 1 36517)), 0, ((Nat.shiftLeft 1 8731)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5149))], [⟨(some 2), 2737, 10, false, 2353⟩, ⟨(some 4), 2280, 9, false, 78⟩, ⟨(some 8), 2253, 13, false, 2249⟩], 0x10000000000000000000000000000000000000000200008200000000000000000⟩, 0⟩,
  ⟨⟨2239, 0, []⟩, ⟨2239, #v[((Nat.shiftLeft 1 20841) ||| (Nat.shiftLeft 1 24932)), 0, 0, 0, ((Nat.shiftLeft 1 7554)), (decodePositions 4 0xc2c8145a4204d80f61), 0, ((Nat.shiftLeft 1 12806) ||| (Nat.shiftLeft 1 28575)), (decodePositions 4 0xc2c81026c190300f61), ((Nat.shiftLeft 1 14714)), ((Nat.shiftLeft 1 24932) ||| (Nat.shiftLeft 1 28575)), 0, 0, ((Nat.shiftLeft 1 3290) ||| (Nat.shiftLeft 1 28575)), ((Nat.shiftLeft 1 16539)), 0, ((Nat.shiftLeft 1 28575)), 0, 0, ((Nat.shiftLeft 1 24932) ||| (Nat.shiftLeft 1 28575)), ((Nat.shiftLeft 1 12806) ||| (Nat.shiftLeft 1 24932)), ((Nat.shiftLeft 1 7554) ||| (Nat.shiftLeft 1 21496)), 0, 0], [⟨(some 0), 4384, 7, true, 1449⟩, ⟨(some 1), 17599, 3, true, 7412⟩, ⟨(some 4), 2286, 9, true, 198⟩, ⟨(some 8), 2248, 0, false, 2248⟩], 0x10000600c0000000400000812000000018020060080000320000000000006⟩, 0⟩,
  ⟨⟨2248, 0, []⟩, ⟨2248, #v[((Nat.shiftLeft 1 13654)), 0, 0, ((Nat.shiftLeft 1 13654) ||| (Nat.shiftLeft 1 17496)), ((Nat.shiftLeft 1 28623)), 0, 0, ((Nat.shiftLeft 1 17496)), ((Nat.shiftLeft 1 4540) ||| (Nat.shiftLeft 1 13654) ||| (Nat.shiftLeft 1 13973)), 0, ((Nat.shiftLeft 1 17496)), 0, 0, ((Nat.shiftLeft 1 17496)), 0, 0, ((Nat.shiftLeft 1 31172)), 0, ((Nat.shiftLeft 1 24687) ||| (Nat.shiftLeft 1 25536)), 0, 0, ((Nat.shiftLeft 1 28623)), ((Nat.shiftLeft 1 17496)), 0], [⟨(some 0), 4375, 7, true, 2996⟩, ⟨(some 1), 17608, 7, true, 7408⟩, ⟨(some 8), 2239, 0, false, 2239⟩, ⟨(some 9), 31288, 3, false, 13727⟩], 0x12000000000180000200000002000000010000060080000020000800000004⟩, 0⟩,
  ⟨⟨2252, 0, []⟩, ⟨2252, #v[((Nat.shiftLeft 1 23812)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28808)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28808)), 0], [⟨(some 0), 4368, 4, false, 20⟩, ⟨(some 1), 17612, 0, false, 17612⟩], 0x10000000000000000000000000000000000000000000000200000000000002⟩, 0⟩,
  ⟨⟨2263, 0, []⟩, ⟨2263, #v[((Nat.shiftLeft 1 21151) ||| (Nat.shiftLeft 1 32169)), 0, 0, ((Nat.shiftLeft 1 32169)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21151) ||| (Nat.shiftLeft 1 32169)), 0, 0, 0], [⟨(some 1), 17623, 3, true, 7772⟩, ⟨(some 9), 31303, 6, true, 7772⟩], 0x4040000000000000000000000000000000000000000000080000000404⟩, 0⟩
]

private theorem mhnbReplayRows12_70_checked : mhnbReplayRows12_70.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_70_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_70 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_70_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
