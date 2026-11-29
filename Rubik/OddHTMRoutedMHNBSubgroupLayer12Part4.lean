module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_4 : List RawMixedReplayRow := [
  ⟨⟨82, 0, []⟩, ⟨82, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 20256)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11994)), 0, 0, 0, 0], [⟨(some 2), 586, 11, true, 344⟩, ⟨(some 7), 7996, 8, false, 2070⟩], 0x100000000000000000000000000000000000000010000000000000⟩, 0⟩,
  ⟨⟨90, 0, []⟩, ⟨90, #v[0, ((Nat.shiftLeft 1 22406) ||| (Nat.shiftLeft 1 30387)), ((Nat.shiftLeft 1 15452) ||| (Nat.shiftLeft 1 16065) ||| (Nat.shiftLeft 1 20229)), ((Nat.shiftLeft 1 14011)), 0, 0, ((Nat.shiftLeft 1 31475)), 0, ((Nat.shiftLeft 1 14011)), 0, ((Nat.shiftLeft 1 14011)), ((Nat.shiftLeft 1 14896)), 0, 0, 0, ((Nat.shiftLeft 1 14900) ||| (Nat.shiftLeft 1 18995)), 0, ((Nat.shiftLeft 1 14900) ||| (Nat.shiftLeft 1 30511) ||| (Nat.shiftLeft 1 38540)), ((Nat.shiftLeft 1 14900) ||| (Nat.shiftLeft 1 30387)), ((Nat.shiftLeft 1 31467)), ((Nat.shiftLeft 1 14544)), ((Nat.shiftLeft 1 14900)), 0, 0], [⟨(some 0), 50, 0, false, 50⟩, ⟨(some 1), 15930, 3, false, 788⟩, ⟨(some 2), 594, 12, true, 145⟩, ⟨(some 3), 618, 2, false, 50⟩, ⟨(some 6), 27450, 7, false, 2810⟩, ⟨(some 7), 8014, 13, false, 2381⟩, ⟨(some 8), 4412, 10, false, 2228⟩, ⟨(some 9), 30570, 2, false, 332⟩], 0x800020100208000020000000000008040000800008000000002140904000⟩, 0⟩,
  ⟨⟨91, 0, []⟩, ⟨91, #v[((Nat.shiftLeft 1 2840)), 0, 0, 0, ((Nat.shiftLeft 1 22583)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 619, 11, true, 53⟩, ⟨(some 4), 132, 12, false, 108⟩], 0x1000000000020⟩, 0⟩,
  ⟨⟨95, 0, []⟩, ⟨95, #v[0, ((Nat.shiftLeft 1 2953) ||| (Nat.shiftLeft 1 20935)), ((Nat.shiftLeft 1 7012) ||| (Nat.shiftLeft 1 25058) ||| (Nat.shiftLeft 1 26540)), 0, 0, ((Nat.shiftLeft 1 30293)), ((Nat.shiftLeft 1 25058) ||| (Nat.shiftLeft 1 26473)), ((Nat.shiftLeft 1 16904)), 0, ((Nat.shiftLeft 1 20229) ||| (Nat.shiftLeft 1 26473) ||| (Nat.shiftLeft 1 30662)), 0, ((Nat.shiftLeft 1 20229)), ((Nat.shiftLeft 1 40197)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30816)), ((Nat.shiftLeft 1 30293)), 0, ((Nat.shiftLeft 1 7012)), 0, 0], [⟨(some 0), 52, 10, true, 3⟩, ⟨(some 1), 15935, 3, false, 6188⟩, ⟨(some 4), 134, 0, true, 128⟩, ⟨(some 8), 4414, 13, false, 2213⟩, ⟨(some 9), 30575, 11, true, 1247⟩], 0x1000000040080000000000000200800002010000408080100000180003000⟩, 0⟩,
  ⟨⟨102, 0, []⟩, ⟨102, #v[(decodePositions 4 0xf97e1bc002c5d01aa0), ((Nat.shiftLeft 1 19333)), 0, ((Nat.shiftLeft 1 6816)), 0, ((Nat.shiftLeft 1 31935)), ((Nat.shiftLeft 1 19333)), ((Nat.shiftLeft 1 21439) ||| (Nat.shiftLeft 1 32931)), 0, ((Nat.shiftLeft 1 19333)), ((Nat.shiftLeft 1 6838)), ((Nat.shiftLeft 1 19333)), 0, 0, ((Nat.shiftLeft 1 24341) ||| (Nat.shiftLeft 1 32055)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5548)), 0, ((Nat.shiftLeft 1 6816) ||| (Nat.shiftLeft 1 19337)), ((Nat.shiftLeft 1 19333))], [⟨(some 0), 41, 0, false, 41⟩, ⟨(some 1), 15942, 5, true, 3020⟩, ⟨(some 8), 4438, 7, false, 41⟩, ⟨(some 9), 30582, 2, true, 3020⟩], 0x8010000040000000000000001800000009000020004040110000000800002606⟩, 0⟩,
  ⟨⟨121, 0, []⟩, ⟨121, #v[0, (decodePositions 5 0x85200ec940da3c0e3400c25), (decodePositions 7 0x25ba8487008d610f2cc1c420100b00f09), 0, (decodePositions 4 0x11ac20dbb80e3400f09), 0, (decodePositions 7 0x214803cb3071080a1ea0dbb81b4781c68), 0, 0, ((Nat.shiftLeft 1 7272) ||| (Nat.shiftLeft 1 13967)), 0, (decodePositions 7 0x2438046b0879660ec941c420078480554), ((Nat.shiftLeft 1 8214) ||| (Nat.shiftLeft 1 34080)), 0, 0, (decodePositions 7 0x2438046b0879660e21008058078480554), 0, (decodePositions 4 0x10a40143d41b4781c68), (decodePositions 5 0x90e011ac21d928388400f09), 0, 0, (decodePositions 7 0x214803cb30764a06ddc0da3c0e3400c25), 0, ((Nat.shiftLeft 1 30282) ||| (Nat.shiftLeft 1 34080))], [⟨(some 0), 141, 0, true, 137⟩, ⟨(some 1), 15961, 3, true, 137⟩, ⟨(some 8), 4729, 4, false, 404⟩, ⟨(some 9), 30385, 2, false, 404⟩], 0xc0020300000181a03000c0c00000006c0c002010000010180040600181a03000⟩, 0⟩,
  ⟨⟨122, 0, []⟩, ⟨122, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38841)), 0, 0], [⟨(some 0), 138, 11, false, 122⟩], 0x10000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨123, 0, []⟩, ⟨123, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10960)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20776)), 0, 0], [⟨(some 0), 139, 11, false, 123⟩, ⟨(some 9), 30387, 2, true, 2036⟩], 0x2000000000000000000000000000000000000000000080000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_4_checked : mhnbReplayRows12_4.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_4_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_4 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_4_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
