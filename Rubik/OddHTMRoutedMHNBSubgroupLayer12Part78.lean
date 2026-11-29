module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_78 : List RawMixedReplayRow := [
  ⟨⟨2729, 0, []⟩, ⟨2729, #v[0, ((Nat.shiftLeft 1 19336) ||| (Nat.shiftLeft 1 31056)), (decodePositions 4 0xf2a01d7a82d948028a), ((Nat.shiftLeft 1 3942)), (decodePositions 4 0x105900bd1014ad80d57), ((Nat.shiftLeft 1 3942)), ((Nat.shiftLeft 1 1184) ||| (Nat.shiftLeft 1 31056)), 0, ((Nat.shiftLeft 1 3942)), ((Nat.shiftLeft 1 19336)), ((Nat.shiftLeft 1 3942)), ((Nat.shiftLeft 1 650) ||| (Nat.shiftLeft 1 13490) ||| (Nat.shiftLeft 1 29575)), ((Nat.shiftLeft 1 10587)), ((Nat.shiftLeft 1 3942)), 0, ((Nat.shiftLeft 1 12100) ||| (Nat.shiftLeft 1 29575)), 0, (decodePositions 5 0x9d5f0f2a01d90c25c40266a), ((Nat.shiftLeft 1 12100)), 0, 0, (decodePositions 4 0xf2a01d90c25c4041e9), ((Nat.shiftLeft 1 3942)), ((Nat.shiftLeft 1 12100) ||| (Nat.shiftLeft 1 29575))], [⟨(some 0), 4734, 10, true, 3380⟩, ⟨(some 1), 17789, 10, true, 7912⟩, ⟨(some 8), 2718, 0, false, 2718⟩, ⟨(some 9), 31469, 3, false, 13966⟩], 0x8050010200000000b0200080400200002c05000024000010120020280001802000⟩, 0⟩,
  ⟨⟨2732, 0, []⟩, ⟨2732, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39074)), 0, 0, ((Nat.shiftLeft 1 11361)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39074)), 0, 0, 0, 0], [⟨(some 2), 2849, 10, true, 2613⟩, ⟨(some 4), 2177, 13, true, 65⟩, ⟨(some 5), 23612, 2, false, 6271⟩], 0x400000000000000000000000020000000800000000000000000000⟩, 0⟩,
  ⟨⟨2743, 0, []⟩, ⟨2743, #v[((Nat.shiftLeft 1 370) ||| (Nat.shiftLeft 1 22490) ||| (Nat.shiftLeft 1 29925)), ((Nat.shiftLeft 1 8920) ||| (Nat.shiftLeft 1 35381)), ((Nat.shiftLeft 1 24554) ||| (Nat.shiftLeft 1 29882) ||| (Nat.shiftLeft 1 39242)), 0, ((Nat.shiftLeft 1 5673) ||| (Nat.shiftLeft 1 24821) ||| (Nat.shiftLeft 1 31710)), ((Nat.shiftLeft 1 29285)), (decodePositions 4 0x13294228d422d40270d), 0, ((Nat.shiftLeft 1 10712) ||| (Nat.shiftLeft 1 29925)), ((Nat.shiftLeft 1 28726) ||| (Nat.shiftLeft 1 35381) ||| (Nat.shiftLeft 1 39242)), 0, ((Nat.shiftLeft 1 18991) ||| (Nat.shiftLeft 1 21681)), (decodePositions 4 0xbfd41341822d4035cf), ((Nat.shiftLeft 1 5103) ||| (Nat.shiftLeft 1 5707) ||| (Nat.shiftLeft 1 27993)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28726)), 0, ((Nat.shiftLeft 1 19674)), (decodePositions 5 0x70360bfd41341824d78270d), 0, ((Nat.shiftLeft 1 24554) ||| (Nat.shiftLeft 1 24821))], [⟨(some 0), 4720, 10, false, 1894⟩, ⟨(some 1), 17865, 7, false, 6105⟩, ⟨(some 4), 2239, 0, false, 2239⟩, ⟨(some 5), 23623, 2, false, 7399⟩, ⟨(some 8), 2669, 0, true, 2067⟩, ⟨(some 9), 31545, 3, true, 6305⟩], 0xc00003000020000100000000000003204404003014200018082060200080a00600⟩, 0⟩,
  ⟨⟨2759, 0, []⟩, ⟨2759, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4557)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 2675, 0, true, 2127⟩], 0x2000000000000000000000000⟩, 0⟩,
  ⟨⟨2762, 0, []⟩, ⟨2762, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8031)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26614))], [⟨(some 8), 2468, 0, true, 1412⟩], 0x400000000000000010000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2810, 0, []⟩, ⟨2810, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30521)), 0, ((Nat.shiftLeft 1 30521)), 0, ((Nat.shiftLeft 1 31668) ||| (Nat.shiftLeft 1 32009)), 0, 0, 0, ((Nat.shiftLeft 1 8453) ||| (Nat.shiftLeft 1 30521)), ((Nat.shiftLeft 1 26194) ||| (Nat.shiftLeft 1 30521)), 0, ((Nat.shiftLeft 1 30521)), 0, 0, ((Nat.shiftLeft 1 30521)), ((Nat.shiftLeft 1 30521)), 0, 0, ((Nat.shiftLeft 1 8397))], [⟨(some 0), 4650, 12, false, 1410⟩, ⟨(some 4), 2691, 10, false, 2381⟩], 0x40000000020040000000200000801000000000100000040000100000000000000⟩, 0⟩,
  ⟨⟨2838, 0, []⟩, ⟨2838, #v[0, 0, 0, ((Nat.shiftLeft 1 37018)), 0, ((Nat.shiftLeft 1 12289)), ((Nat.shiftLeft 1 34893)), 0, ((Nat.shiftLeft 1 37018)), 0, ((Nat.shiftLeft 1 27126)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34893)), ((Nat.shiftLeft 1 27126)), 0, 0, 0, ((Nat.shiftLeft 1 20347))], [⟨(some 0), 4625, 10, true, 1425⟩, ⟨(some 9), 31642, 3, true, 6428⟩], 0x800000000000050000000000000000000000008004000010000100080000000000⟩, 0⟩,
  ⟨⟨2907, 0, []⟩, ⟨2907, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13752)), 0, 0, ((Nat.shiftLeft 1 38780)), 0, 0, ((Nat.shiftLeft 1 38780)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3400, 10, false, 922⟩, ⟨(some 7), 7227, 13, false, 922⟩], 0x100000000040000004000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_78_checked : mhnbReplayRows12_78.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_78_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_78 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_78_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
