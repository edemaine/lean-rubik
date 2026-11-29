module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_57 : List RawMixedReplayRow := [
  ⟨⟨1825, 0, []⟩, ⟨1825, #v[((Nat.shiftLeft 1 30702) ||| (Nat.shiftLeft 1 39055)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39486)), 0, ((Nat.shiftLeft 1 9108)), ((Nat.shiftLeft 1 23641)), 0, ((Nat.shiftLeft 1 31105)), 0, ((Nat.shiftLeft 1 29938) ||| (Nat.shiftLeft 1 38975)), 0, 0, 0, ((Nat.shiftLeft 1 28641) ||| (Nat.shiftLeft 1 31105)), 0, 0, 0, 0, 0], [⟨(some 0), 2037, 10, true, 1859⟩, ⟨(some 1), 16951, 5, false, 5399⟩, ⟨(some 2), 1112, 0, false, 1112⟩, ⟨(some 5), 21769, 10, false, 5390⟩, ⟨(some 8), 3047, 0, false, 3047⟩], 0x1080000000002000002000010040000100000000000000000208⟩, 0⟩,
  ⟨⟨1829, 0, []⟩, ⟨1829, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15869) ||| (Nat.shiftLeft 1 33157)), ((Nat.shiftLeft 1 18501)), 0, 0, ((Nat.shiftLeft 1 14063) ||| (Nat.shiftLeft 1 18501)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18501)), 0, 0, ((Nat.shiftLeft 1 18501)), 0, ((Nat.shiftLeft 1 19145) ||| (Nat.shiftLeft 1 35619)), 0, ((Nat.shiftLeft 1 6993)), 0], [⟨(some 0), 2038, 0, false, 2038⟩, ⟨(some 1), 16955, 11, false, 6159⟩, ⟨(some 3), 3997, 10, false, 2635⟩, ⟨(some 8), 3043, 0, false, 3043⟩, ⟨(some 9), 32099, 13, true, 6923⟩], 0x8002020000080000000400000000000002020000000090800000000000000⟩, 0⟩,
  ⟨⟨1836, 0, []⟩, ⟨1836, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29197)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10924) ||| (Nat.shiftLeft 1 29197)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 2025, 0, false, 2025⟩, ⟨(some 9), 32102, 6, true, 1847⟩], 0x100800000000000000000000020000000000000000⟩, 0⟩,
  ⟨⟨1837, 0, []⟩, ⟨1837, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30295)), 0, 0], [⟨(some 9), 32103, 4, false, 6281⟩], 0x2000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1839, 0, []⟩, ⟨1839, #v[0, 0, ((Nat.shiftLeft 1 34794)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34794)), 0, ((Nat.shiftLeft 1 37677)), ((Nat.shiftLeft 1 28068)), ((Nat.shiftLeft 1 39141)), 0, ((Nat.shiftLeft 1 14645) ||| (Nat.shiftLeft 1 34794)), 0, ((Nat.shiftLeft 1 28068)), ((Nat.shiftLeft 1 28068)), 0, 0, 0, 0, ((Nat.shiftLeft 1 17379) ||| (Nat.shiftLeft 1 23713) ||| (Nat.shiftLeft 1 34794))], [⟨(some 0), 2027, 0, false, 2027⟩, ⟨(some 1), 16957, 11, false, 6149⟩, ⟨(some 3), 3986, 9, false, 3386⟩, ⟨(some 8), 3041, 10, false, 1955⟩], 0x40c000000000000100200000400008004004000010000000000000000000800000⟩, 0⟩,
  ⟨⟨1841, 0, []⟩, ⟨1841, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39778)), 0, ((Nat.shiftLeft 1 6040)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15737)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28465)), 0, 0, ((Nat.shiftLeft 1 5031)), 0, 0, 0], [⟨(some 1), 16960, 11, false, 6160⟩, ⟨(some 4), 4712, 10, false, 1172⟩, ⟨(some 8), 3036, 9, true, 1950⟩], 0x2000000001000000000000200000000000000080010000000000000000⟩, 0⟩,
  ⟨⟨1843, 0, []⟩, ⟨1843, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9914) ||| (Nat.shiftLeft 1 38137)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4170)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 16967, 11, false, 6153⟩, ⟨(some 4), 4719, 10, false, 1845⟩], 0x4000000000000000000000000000200000000000000⟩, 0⟩,
  ⟨⟨1844, 0, []⟩, ⟨1844, #v[((Nat.shiftLeft 1 1315)), 0, ((Nat.shiftLeft 1 25839)), 0, 0, 0, ((Nat.shiftLeft 1 25839)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34837)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34837)), 0, ((Nat.shiftLeft 1 34837))], [⟨(some 0), 2016, 4, true, 123⟩, ⟨(some 1), 16965, 11, false, 6165⟩, ⟨(some 3), 3991, 10, false, 1196⟩], 0x8000020000000000000000800000000000000000000000080000000000800010⟩, 0⟩
]

private theorem mhnbReplayRows12_57_checked : mhnbReplayRows12_57.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_57_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_57 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_57_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
