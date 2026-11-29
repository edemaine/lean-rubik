module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_68 : List RawMixedReplayRow := [
  ⟨⟨2097, 0, []⟩, ⟨2097, #v[0, 0, ((Nat.shiftLeft 1 11578)), 0, 0, ((Nat.shiftLeft 1 5158)), 0, ((Nat.shiftLeft 1 10089)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11578)), 0, ((Nat.shiftLeft 1 10089)), ((Nat.shiftLeft 1 97) ||| (Nat.shiftLeft 1 35831)), 0, 0, ((Nat.shiftLeft 1 11578))], [⟨(some 0), 1764, 10, true, 924⟩, ⟨(some 9), 32336, 2, false, 12574⟩], 0x4000000020040000100000000000000000000000000040020000000000800000⟩, 0⟩,
  ⟨⟨2101, 0, []⟩, ⟨2101, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30193)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 3657, 7, false, 2927⟩], 0x4000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2119, 0, []⟩, ⟨2119, #v[0, ((Nat.shiftLeft 1 6532)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39374)), ((Nat.shiftLeft 1 9311)), ((Nat.shiftLeft 1 31376)), 0, 0, 0, 0, ((Nat.shiftLeft 1 9311)), 0, ((Nat.shiftLeft 1 39374)), ((Nat.shiftLeft 1 17710)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17889))], [⟨(some 0), 1744, 10, true, 861⟩, ⟨(some 1), 17238, 8, false, 5494⟩, ⟨(some 3), 3607, 13, false, 31⟩, ⟨(some 6), 27321, 12, false, 6801⟩, ⟨(some 9), 32363, 3, true, 7149⟩], 0x8000000000000020001000004000000000000010101000000000000000002000⟩, 0⟩,
  ⟨⟨2120, 0, []⟩, ⟨2120, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23481)), ((Nat.shiftLeft 1 23481)), 0, ((Nat.shiftLeft 1 23481)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4883, 10, true, 2001⟩, ⟨(some 5), 22286, 10, false, 7862⟩], 0x2000008020000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2122, 0, []⟩, ⟨2122, #v[((Nat.shiftLeft 1 123)), 0, ((Nat.shiftLeft 1 28615)), 0, ((Nat.shiftLeft 1 28615)), ((Nat.shiftLeft 1 123)), ((Nat.shiftLeft 1 32014)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 123)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1742, 6, false, 1136⟩, ⟨(some 1), 17241, 11, false, 6455⟩, ⟨(some 9), 32358, 8, true, 5374⟩], 0x400000000000000000000000010000200200100000004⟩, 0⟩,
  ⟨⟨2124, 0, []⟩, ⟨2124, #v[0, 0, 0, ((Nat.shiftLeft 1 2533)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21258)), 0, 0, 0, 0], [⟨(some 8), 3333, 0, true, 1385⟩, ⟨(some 9), 32365, 3, true, 1389⟩], 0x8000000000000000000000000000000000000000000040000000000⟩, 0⟩,
  ⟨⟨2127, 0, []⟩, ⟨2127, #v[((Nat.shiftLeft 1 1969) ||| (Nat.shiftLeft 1 30402)), 0, 0, (decodePositions 4 0x6ef00cd340bbd807b1), 0, (decodePositions 9 0x9b6212e981db08316405ff40669a0bf140c52007b1), 0, ((Nat.shiftLeft 1 8333) ||| (Nat.shiftLeft 1 14200) ||| (Nat.shiftLeft 1 32110)), (decodePositions 4 0xed840629003d880429), 0, ((Nat.shiftLeft 1 13133) ||| (Nat.shiftLeft 1 30402)), 0, 0, ((Nat.shiftLeft 1 1969)), ((Nat.shiftLeft 1 1969) ||| (Nat.shiftLeft 1 2040)), 0, 0, 0, 0, ((Nat.shiftLeft 1 13133)), ((Nat.shiftLeft 1 13133) ||| (Nat.shiftLeft 1 14200)), 0, ((Nat.shiftLeft 1 1969)), 0], [⟨(some 2), 958, 0, false, 958⟩, ⟨(some 3), 3615, 13, false, 35⟩, ⟨(some 4), 4894, 0, true, 2362⟩, ⟨(some 5), 22273, 12, true, 1423⟩, ⟨(some 7), 7161, 3, true, 6443⟩, ⟨(some 8), 3335, 0, true, 1305⟩], 0x800000200400000000000082100000000080002700c0001980004c000000220⟩, 0⟩,
  ⟨⟨2129, 0, []⟩, ⟨2129, #v[0, ((Nat.shiftLeft 1 10531)), ((Nat.shiftLeft 1 11274)), ((Nat.shiftLeft 1 2598)), ((Nat.shiftLeft 1 7745)), ((Nat.shiftLeft 1 31515)), 0, 0, 0, ((Nat.shiftLeft 1 1117)), 0, 0, ((Nat.shiftLeft 1 7745)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10531))], [⟨(some 0), 1734, 5, true, 298⟩, ⟨(some 1), 17252, 11, false, 6452⟩, ⟨(some 2), 956, 0, false, 956⟩, ⟨(some 7), 7163, 0, false, 7163⟩], 0x10000000000000000000000000000002000000040000000000100200840004000⟩, 0⟩
]

private theorem mhnbReplayRows12_68_checked : mhnbReplayRows12_68.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_68_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_68 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_68_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
