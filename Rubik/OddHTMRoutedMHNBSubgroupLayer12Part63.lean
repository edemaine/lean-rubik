module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_63 : List RawMixedReplayRow := [
  ⟨⟨1988, 0, []⟩, ⟨1988, #v[0, 0, ((Nat.shiftLeft 1 17115)), 0, ((Nat.shiftLeft 1 26224)), ((Nat.shiftLeft 1 30685)), 0, 0, ((Nat.shiftLeft 1 8542)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15130)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1872, 4, false, 388⟩, ⟨(some 1), 17106, 14, false, 5331⟩, ⟨(some 4), 4381, 10, false, 1484⟩, ⟨(some 5), 22101, 4, true, 5920⟩], 0x10000000000000400000001000400000800000⟩, 0⟩,
  ⟨⟨1990, 0, []⟩, ⟨1990, #v[((Nat.shiftLeft 1 14236) ||| (Nat.shiftLeft 1 24755)), 0, 0, ((Nat.shiftLeft 1 24755)), 0, ((Nat.shiftLeft 1 18930) ||| (Nat.shiftLeft 1 24755)), 0, ((Nat.shiftLeft 1 24755)), 0, ((Nat.shiftLeft 1 18331)), ((Nat.shiftLeft 1 1795) ||| (Nat.shiftLeft 1 18930)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1795)), 0], [⟨(some 1), 17111, 11, false, 6105⟩, ⟨(some 8), 3366, 6, true, 198⟩, ⟨(some 9), 32229, 4, true, 11685⟩], 0x10000000000000000000000000000000812000008000030000080000000404⟩, 0⟩,
  ⟨⟨1991, 0, []⟩, ⟨1991, #v[((Nat.shiftLeft 1 25120)), 0, 0, 0, ((Nat.shiftLeft 1 19036)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23200)), 0, 0, ((Nat.shiftLeft 1 25120) ||| (Nat.shiftLeft 1 33887)), (decodePositions 4 0x13472246f840d607e6a), 0, 0, 0, ((Nat.shiftLeft 1 9521) ||| (Nat.shiftLeft 1 13807)), ((Nat.shiftLeft 1 33196)), 0, 0, 0, ((Nat.shiftLeft 1 14801))], [⟨(some 1), 17110, 7, false, 5349⟩, ⟨(some 2), 1375, 0, false, 1375⟩, ⟨(some 3), 3774, 6, false, 1226⟩, ⟨(some 5), 22099, 3, false, 1384⟩, ⟨(some 7), 7007, 0, false, 7007⟩, ⟨(some 9), 32228, 0, true, 14132⟩], 0x200000000000100200000000112202000000020000000000000001000000000004⟩, 0⟩,
  ⟨⟨1999, 0, []⟩, ⟨1999, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 37011)), 0, 0, 0, 0, ((Nat.shiftLeft 1 38314)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25362)), ((Nat.shiftLeft 1 25362) ||| (Nat.shiftLeft 1 26328) ||| (Nat.shiftLeft 1 26787)), 0, 0, 0, 0, 0], [⟨(some 0), 1864, 10, false, 1817⟩, ⟨(some 1), 17047, 8, false, 5254⟩, ⟨(some 8), 3446, 0, false, 3446⟩, ⟨(some 9), 32193, 8, false, 8819⟩], 0x18120000000000000000000000010000000000000400000000000⟩, 0⟩,
  ⟨⟨2000, 0, []⟩, ⟨2000, #v[0, ((Nat.shiftLeft 1 30860)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 3448, 10, true, 2014⟩], 0x100000⟩, 0⟩,
  ⟨⟨2001, 0, []⟩, ⟨2001, #v[((Nat.shiftLeft 1 4416) ||| (Nat.shiftLeft 1 20497)), 0, 0, 0, ((Nat.shiftLeft 1 8147) ||| (Nat.shiftLeft 1 32277)), (decodePositions 5 0x229403f8604c9002838035e), ((Nat.shiftLeft 1 1344) ||| (Nat.shiftLeft 1 14437)), 0, 0, ((Nat.shiftLeft 1 9256)), ((Nat.shiftLeft 1 4416) ||| (Nat.shiftLeft 1 15909)), ((Nat.shiftLeft 1 8147)), 0, 0, ((Nat.shiftLeft 1 512)), 0, 0, ((Nat.shiftLeft 1 9256)), ((Nat.shiftLeft 1 357) ||| (Nat.shiftLeft 1 14437)), ((Nat.shiftLeft 1 1680)), ((Nat.shiftLeft 1 39552)), 0, 0, ((Nat.shiftLeft 1 9256))], [⟨(some 0), 1860, 10, false, 1814⟩, ⟨(some 1), 17049, 11, false, 5879⟩, ⟨(some 2), 1402, 0, false, 1402⟩, ⟨(some 4), 4330, 13, false, 51⟩, ⟨(some 5), 22167, 5, false, 7167⟩, ⟨(some 7), 7033, 8, false, 155⟩, ⟨(some 8), 3449, 0, false, 3449⟩], 0x40000000400405001000000002000000010088100000004011000800000000024⟩, 0⟩,
  ⟨⟨2002, 0, []⟩, ⟨2002, #v[((Nat.shiftLeft 1 29325) ||| (Nat.shiftLeft 1 39385)), 0, 0, 0, 0, (decodePositions 4 0x1349022a8c284303fba), 0, ((Nat.shiftLeft 1 25664)), ((Nat.shiftLeft 1 6523) ||| (Nat.shiftLeft 1 31102)), 0, ((Nat.shiftLeft 1 12678) ||| (Nat.shiftLeft 1 25664)), ((Nat.shiftLeft 1 18548)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11734)), 0, 0, 0, 0, ((Nat.shiftLeft 1 39385)), 0], [⟨(some 0), 1862, 10, false, 1838⟩, ⟨(some 1), 17050, 7, false, 5392⟩, ⟨(some 8), 3445, 0, true, 3043⟩, ⟨(some 9), 32195, 8, false, 6923⟩], 0x1000000000000000200000000000000008810004024000020200000000000404⟩, 0⟩,
  ⟨⟨2003, 0, []⟩, ⟨2003, #v[0, 0, 0, ((Nat.shiftLeft 1 25370)), 0, 0, 0, ((Nat.shiftLeft 1 25370)), 0, 0, 0, 0, ((Nat.shiftLeft 1 35214)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4328, 13, false, 61⟩, ⟨(some 5), 22169, 13, true, 6929⟩], 0x20000000000000800000000008000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_63_checked : mhnbReplayRows12_63.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_63_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_63 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_63_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
