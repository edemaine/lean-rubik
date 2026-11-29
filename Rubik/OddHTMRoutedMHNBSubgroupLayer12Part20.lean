module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_20 : List RawMixedReplayRow := [
  ⟨⟨799, 0, []⟩, ⟨799, #v[0, 0, ((Nat.shiftLeft 1 30415)), 0, ((Nat.shiftLeft 1 19146)), ((Nat.shiftLeft 1 27244)), ((Nat.shiftLeft 1 39359)), 0, ((Nat.shiftLeft 1 27244)), 0, ((Nat.shiftLeft 1 31787)), ((Nat.shiftLeft 1 39359)), 0, ((Nat.shiftLeft 1 27244) ||| (Nat.shiftLeft 1 31787)), ((Nat.shiftLeft 1 27244)), ((Nat.shiftLeft 1 64) ||| (Nat.shiftLeft 1 17705)), ((Nat.shiftLeft 1 31787)), 0, 0, 0, ((Nat.shiftLeft 1 31787)), 0, ((Nat.shiftLeft 1 27244)), 0], [⟨(some 2), 4183, 0, true, 1399⟩, ⟨(some 7), 6193, 8, false, 2384⟩], 0x20000080000000010021040004000010400001000000200410000002000000⟩, 0⟩,
  ⟨⟨802, 0, []⟩, ⟨802, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9430)), 0, ((Nat.shiftLeft 1 1832)), 0, ((Nat.shiftLeft 1 14667)), 0, ((Nat.shiftLeft 1 16323)), ((Nat.shiftLeft 1 14667)), ((Nat.shiftLeft 1 1832) ||| (Nat.shiftLeft 1 28685)), ((Nat.shiftLeft 1 35212)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8702))], [⟨(some 0), 782, 0, false, 782⟩, ⟨(some 1), 15202, 13, true, 965⟩, ⟨(some 2), 4186, 0, true, 1270⟩, ⟨(some 3), 4930, 5, false, 882⟩, ⟨(some 6), 26242, 10, true, 6094⟩, ⟨(some 7), 6196, 8, false, 2072⟩], 0x800000000000008c001010000008000020000040000000000000000000000000⟩, 0⟩,
  ⟨⟨803, 0, []⟩, ⟨803, #v[((Nat.shiftLeft 1 8045)), ((Nat.shiftLeft 1 28941)), 0, 0, 0, ((Nat.shiftLeft 1 7865) ||| (Nat.shiftLeft 1 18847)), ((Nat.shiftLeft 1 31806)), 0, ((Nat.shiftLeft 1 11017)), 0, ((Nat.shiftLeft 1 7865)), 0, 0, ((Nat.shiftLeft 1 6885) ||| (Nat.shiftLeft 1 8045)), ((Nat.shiftLeft 1 24979)), 0, ((Nat.shiftLeft 1 8045)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36709))], [⟨(some 0), 783, 0, false, 783⟩, ⟨(some 1), 15203, 13, true, 1091⟩, ⟨(some 8), 1408, 0, false, 1408⟩, ⟨(some 9), 32723, 7, true, 6083⟩], 0x40000000000000000004000009020000010000000400000a0000000000100004⟩, 0⟩,
  ⟨⟨810, 0, []⟩, ⟨810, #v[0, ((Nat.shiftLeft 1 13515)), ((Nat.shiftLeft 1 2272)), 0, 0, 0, ((Nat.shiftLeft 1 3691) ||| (Nat.shiftLeft 1 9219) ||| (Nat.shiftLeft 1 13515)), 0, 0, ((Nat.shiftLeft 1 2272) ||| (Nat.shiftLeft 1 13050) ||| (Nat.shiftLeft 1 13347)), 0, ((Nat.shiftLeft 1 2550)), 0, 0, 0, ((Nat.shiftLeft 1 2550) ||| (Nat.shiftLeft 1 3691) ||| (Nat.shiftLeft 1 13515)), 0, 0, ((Nat.shiftLeft 1 13347)), 0, 0, ((Nat.shiftLeft 1 13050)), 0, ((Nat.shiftLeft 1 2272) ||| (Nat.shiftLeft 1 13201))], [⟨(some 2), 4194, 0, true, 1242⟩, ⟨(some 4), 1573, 0, true, 859⟩, ⟨(some 5), 21214, 2, true, 7142⟩, ⟨(some 7), 6214, 0, false, 6214⟩], 0x210000100000000200000028000000000080000140000005200000000002020000⟩, 0⟩,
  ⟨⟨811, 0, []⟩, ⟨811, #v[0, 0, 0, ((Nat.shiftLeft 1 40288)), 0, ((Nat.shiftLeft 1 7324)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 771, 10, true, 291⟩, ⟨(some 8), 1413, 0, false, 1413⟩], 0x100040000000000⟩, 0⟩,
  ⟨⟨822, 0, []⟩, ⟨822, #v[0, ((Nat.shiftLeft 1 7899)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7899)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15222, 7, false, 342⟩], 0x20000000000000000000002000⟩, 0⟩,
  ⟨⟨828, 0, []⟩, ⟨828, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 784) ||| (Nat.shiftLeft 1 28898))], [⟨(some 1), 15228, 2, false, 148⟩, ⟨(some 9), 32748, 12, false, 2289⟩], 0x808000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨847, 0, []⟩, ⟨847, #v[((Nat.shiftLeft 1 38943)), 0, ((Nat.shiftLeft 1 18279)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31051)), 0, 0, ((Nat.shiftLeft 1 15664)), ((Nat.shiftLeft 1 31891)), ((Nat.shiftLeft 1 778) ||| (Nat.shiftLeft 1 31891)), ((Nat.shiftLeft 1 31736)), ((Nat.shiftLeft 1 31891)), ((Nat.shiftLeft 1 15189)), 0, ((Nat.shiftLeft 1 31891)), ((Nat.shiftLeft 1 31891)), ((Nat.shiftLeft 1 15189)), ((Nat.shiftLeft 1 31891)), 0], [⟨(some 0), 856, 0, false, 856⟩, ⟨(some 3), 4902, 0, true, 2022⟩, ⟨(some 4), 2046, 0, false, 2046⟩, ⟨(some 5), 21025, 3, false, 2303⟩, ⟨(some 6), 26071, 5, true, 5495⟩, ⟨(some 8), 1199, 0, false, 1199⟩, ⟨(some 9), 32551, 13, false, 6799⟩], 0x10008020080000080408000c020002000001000000000000000000004000080⟩, 0⟩
]

private theorem mhnbReplayRows12_20_checked : mhnbReplayRows12_20.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_20_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_20 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_20_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
