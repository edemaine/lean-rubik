module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_115 : List RawMixedReplayRow := [
  ⟨⟨6869, 0, []⟩, ⟨6869, #v[((Nat.shiftLeft 1 14778)), 0, ((Nat.shiftLeft 1 13707) ||| (Nat.shiftLeft 1 18539)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20012)), 0, ((Nat.shiftLeft 1 17618)), 0, 0, 0, ((Nat.shiftLeft 1 14778)), 0], [⟨(some 0), 7078, 14, false, 5271⟩, ⟨(some 2), 6150, 9, false, 359⟩, ⟨(some 5), 1613, 4, false, 185⟩, ⟨(some 8), 38323, 2, false, 5519⟩], 0x20000000001000000800000000000000000000000000000000000080800008⟩, 0⟩,
  ⟨⟨6877, 0, []⟩, ⟨6877, #v[((Nat.shiftLeft 1 7994)), 0, ((Nat.shiftLeft 1 8860)), ((Nat.shiftLeft 1 20645)), ((Nat.shiftLeft 1 22683)), ((Nat.shiftLeft 1 7994) ||| (Nat.shiftLeft 1 22081)), ((Nat.shiftLeft 1 8860)), ((Nat.shiftLeft 1 20645)), ((Nat.shiftLeft 1 7994)), ((Nat.shiftLeft 1 31293)), ((Nat.shiftLeft 1 34215)), ((Nat.shiftLeft 1 25378) ||| (Nat.shiftLeft 1 25491)), 0, ((Nat.shiftLeft 1 7994) ||| (Nat.shiftLeft 1 20645)), 0, ((Nat.shiftLeft 1 22683) ||| (Nat.shiftLeft 1 25378)), ((Nat.shiftLeft 1 20645)), 0, 0, 0, ((Nat.shiftLeft 1 20645) ||| (Nat.shiftLeft 1 22081)), ((Nat.shiftLeft 1 25491)), ((Nat.shiftLeft 1 20645)), ((Nat.shiftLeft 1 8860) ||| (Nat.shiftLeft 1 25378))], [⟨(some 1), 11197, 11, false, 6869⟩, ⟨(some 4), 9750, 14, true, 1124⟩, ⟨(some 5), 1621, 0, true, 1147⟩, ⟨(some 9), 6895, 5, true, 5195⟩], 0x880080020600000000004084000030000808080200200400801004008010000040⟩, 0⟩,
  ⟨⟨6880, 0, []⟩, ⟨6880, #v[0, ((Nat.shiftLeft 1 14050) ||| (Nat.shiftLeft 1 16462)), ((Nat.shiftLeft 1 27494) ||| (Nat.shiftLeft 1 29616)), 0, ((Nat.shiftLeft 1 14050) ||| (Nat.shiftLeft 1 25603)), 0, ((Nat.shiftLeft 1 11116) ||| (Nat.shiftLeft 1 27494)), 0, 0, ((Nat.shiftLeft 1 17495) ||| (Nat.shiftLeft 1 21940)), 0, 0, ((Nat.shiftLeft 1 13418) ||| (Nat.shiftLeft 1 27494)), 0, ((Nat.shiftLeft 1 1361)), ((Nat.shiftLeft 1 14050)), 0, ((Nat.shiftLeft 1 27494) ||| (Nat.shiftLeft 1 29616)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5169))], [⟨(some 0), 7063, 8, false, 5363⟩, ⟨(some 3), 9024, 9, true, 3985⟩, ⟨(some 6), 21857, 10, false, 6664⟩, ⟨(some 8), 38317, 2, false, 5489⟩, ⟨(some 9), 6898, 5, false, 1287⟩], 0x800000000000000020000040004000600000001400000010080060000100108000⟩, 0⟩,
  ⟨⟨6881, 0, []⟩, ⟨6881, #v[0, ((Nat.shiftLeft 1 37435)), 0, 0, ((Nat.shiftLeft 1 37829) ||| (Nat.shiftLeft 1 39418)), 0, 0, 0, 0, ((Nat.shiftLeft 1 10803)), 0, ((Nat.shiftLeft 1 37829)), 0, 0, 0, ((Nat.shiftLeft 1 37829)), 0, ((Nat.shiftLeft 1 37829)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37829))], [⟨(some 8), 38316, 2, false, 5429⟩, ⟨(some 9), 6899, 5, true, 6635⟩], 0x400000000000000010000040000000000400001000000000000020000000200000⟩, 0⟩,
  ⟨⟨6884, 0, []⟩, ⟨6884, #v[0, 0, 0, ((Nat.shiftLeft 1 25754)), 0, 0, ((Nat.shiftLeft 1 3484)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10517)), 0, 0, 0, ((Nat.shiftLeft 1 6358)), ((Nat.shiftLeft 1 10517)), 0, 0, 0, ((Nat.shiftLeft 1 3484)), 0, 0], [⟨(some 0), 7056, 3, false, 470⟩, ⟨(some 3), 9031, 5, false, 8935⟩, ⟨(some 5), 1628, 0, true, 1292⟩, ⟨(some 8), 38312, 12, true, 7675⟩], 0x10000000010001000000000200000000000000000080000008000000000⟩, 0⟩,
  ⟨⟨6885, 0, []⟩, ⟨6885, #v[0, ((Nat.shiftLeft 1 35679)), 0, ((Nat.shiftLeft 1 29977)), ((Nat.shiftLeft 1 17101)), ((Nat.shiftLeft 1 1435) ||| (Nat.shiftLeft 1 38161) ||| (Nat.shiftLeft 1 38809)), 0, ((Nat.shiftLeft 1 305) ||| (Nat.shiftLeft 1 1438) ||| (Nat.shiftLeft 1 29027)), ((Nat.shiftLeft 1 25678)), ((Nat.shiftLeft 1 12289) ||| (Nat.shiftLeft 1 26898) ||| (Nat.shiftLeft 1 35679)), ((Nat.shiftLeft 1 8604)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26656)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35679)), 0, ((Nat.shiftLeft 1 35679))], [⟨(some 0), 7057, 8, false, 323⟩, ⟨(some 1), 11205, 11, false, 6885⟩, ⟨(some 8), 38313, 12, true, 7677⟩, ⟨(some 9), 6906, 5, true, 755⟩], 0x4000010000000000000000800000000000802032004040000320000400001000⟩, 0⟩,
  ⟨⟨6903, 0, []⟩, ⟨6903, #v[0, ((Nat.shiftLeft 1 26187)), ((Nat.shiftLeft 1 11335) ||| (Nat.shiftLeft 1 13526)), 0, ((Nat.shiftLeft 1 13526) ||| (Nat.shiftLeft 1 15666)), 0, ((Nat.shiftLeft 1 11335) ||| (Nat.shiftLeft 1 37301)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13526) ||| (Nat.shiftLeft 1 15666) ||| (Nat.shiftLeft 1 36883)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11143) ||| (Nat.shiftLeft 1 26187)), 0, ((Nat.shiftLeft 1 30408)), 0, ((Nat.shiftLeft 1 30408)), ((Nat.shiftLeft 1 11143))], [⟨(some 2), 6214, 0, false, 6214⟩, ⟨(some 4), 9726, 14, true, 1242⟩, ⟨(some 5), 1573, 0, true, 859⟩, ⟨(some 7), 26917, 9, true, 7142⟩], 0x200400000400004000000000000000140000000000000004800014000010004000⟩, 0⟩,
  ⟨⟨6904, 0, []⟩, ⟨6904, #v[0, ((Nat.shiftLeft 1 21807)), 0, ((Nat.shiftLeft 1 7909)), ((Nat.shiftLeft 1 4296) ||| (Nat.shiftLeft 1 21807)), 0, ((Nat.shiftLeft 1 4296)), 0, ((Nat.shiftLeft 1 21665)), ((Nat.shiftLeft 1 20491)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7909)), ((Nat.shiftLeft 1 4296)), 0, ((Nat.shiftLeft 1 21807)), ((Nat.shiftLeft 1 21373)), ((Nat.shiftLeft 1 7909)), ((Nat.shiftLeft 1 7909)), 0, 0, 0], [⟨(some 0), 7039, 8, false, 5195⟩, ⟨(some 2), 6213, 0, false, 6213⟩, ⟨(some 7), 26921, 13, true, 6785⟩, ⟨(some 9), 6869, 0, false, 6869⟩], 0x10020000a0000001002000000000002000080000200040801000200000⟩, 0⟩
]

private theorem mhnbReplayRows12_115_checked : mhnbReplayRows12_115.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_115_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_115 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_115_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
