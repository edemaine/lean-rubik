module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_92 : List RawMixedReplayRow := [
  ⟨⟨5799, 0, []⟩, ⟨5799, #v[0, ((Nat.shiftLeft 1 24590)), ((Nat.shiftLeft 1 7320)), 0, ((Nat.shiftLeft 1 7657) ||| (Nat.shiftLeft 1 7725)), ((Nat.shiftLeft 1 36173)), 0, 0, ((Nat.shiftLeft 1 13288)), ((Nat.shiftLeft 1 2096) ||| (Nat.shiftLeft 1 8649)), 0, ((Nat.shiftLeft 1 2186)), 0, 0, 0, ((Nat.shiftLeft 1 21593)), ((Nat.shiftLeft 1 23278) ||| (Nat.shiftLeft 1 36173)), ((Nat.shiftLeft 1 24590)), 0, ((Nat.shiftLeft 1 4588)), 0, ((Nat.shiftLeft 1 17899)), ((Nat.shiftLeft 1 29574)), ((Nat.shiftLeft 1 24590))], [⟨(some 0), 5867, 0, false, 5867⟩, ⟨(some 2), 9165, 11, true, 7121⟩, ⟨(some 3), 9987, 14, false, 6949⟩, ⟨(some 4), 6628, 14, true, 1144⟩, ⟨(some 5), 1021, 10, true, 1004⟩, ⟨(some 6), 21301, 10, false, 6944⟩, ⟨(some 7), 25981, 5, false, 5828⟩, ⟨(some 9), 7755, 5, false, 7015⟩], 0x11000010000400000404001000000000200000800800000002041000002004000⟩, 0⟩,
  ⟨⟨5800, 0, []⟩, ⟨5800, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 101)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32791)), 0, ((Nat.shiftLeft 1 32791)), ((Nat.shiftLeft 1 1233) ||| (Nat.shiftLeft 1 32791)), 0, 0, 0, 0, 0], [⟨(some 0), 5863, 3, false, 5254⟩, ⟨(some 8), 36641, 6, false, 8819⟩, ⟨(some 9), 7756, 0, false, 7756⟩], 0x18010000040000000000000000000000040000000000000000000⟩, 0⟩,
  ⟨⟨5801, 0, []⟩, ⟨5801, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15693)), 0, ((Nat.shiftLeft 1 28700)), 0, 0, ((Nat.shiftLeft 1 11113)), ((Nat.shiftLeft 1 2542)), ((Nat.shiftLeft 1 4808) ||| (Nat.shiftLeft 1 24416)), ((Nat.shiftLeft 1 8060) ||| (Nat.shiftLeft 1 34053)), 0, ((Nat.shiftLeft 1 2390) ||| (Nat.shiftLeft 1 33462)), 0, 0, ((Nat.shiftLeft 1 4959)), 0, 0, 0], [⟨(some 0), 5862, 14, false, 2022⟩, ⟨(some 1), 10241, 2, false, 1841⟩, ⟨(some 5), 1024, 10, true, 987⟩, ⟨(some 8), 36640, 2, true, 7120⟩, ⟨(some 9), 7757, 15, true, 7015⟩], 0x4000000010000088001801200000002000000080000000000000000000⟩, 0⟩,
  ⟨⟨5804, 0, []⟩, ⟨5804, #v[0, ((Nat.shiftLeft 1 36149)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3709)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36149)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5856, 8, false, 104⟩, ⟨(some 9), 7775, 0, false, 7775⟩], 0x80000000000000000000000000080000000000200000⟩, 0⟩,
  ⟨⟨5817, 0, []⟩, ⟨5817, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 6140)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34200)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 6666, 5, false, 759⟩, ⟨(some 5), 987, 0, false, 987⟩], 0x80000000000000000002000000000000⟩, 0⟩,
  ⟨⟨5819, 0, []⟩, ⟨5819, #v[0, ((Nat.shiftLeft 1 10347)), 0, 0, 0, 0, ((Nat.shiftLeft 1 10672)), 0, 0, ((Nat.shiftLeft 1 20541)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9919)), ((Nat.shiftLeft 1 31928)), 0, ((Nat.shiftLeft 1 35660)), ((Nat.shiftLeft 1 18703)), ((Nat.shiftLeft 1 3079)), 0, ((Nat.shiftLeft 1 3079) ||| (Nat.shiftLeft 1 4365))], [⟨(some 0), 5847, 0, false, 5847⟩, ⟨(some 1), 10259, 2, true, 1283⟩, ⟨(some 8), 36611, 1, true, 1287⟩, ⟨(some 9), 7738, 7, true, 5489⟩], 0x404001000028000010000200000000000000002000000000100000000000100000⟩, 0⟩,
  ⟨⟨5823, 0, []⟩, ⟨5823, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16126)), 0, ((Nat.shiftLeft 1 14900)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8618) ||| (Nat.shiftLeft 1 32745)), 0, 0, 0, ((Nat.shiftLeft 1 8313) ||| (Nat.shiftLeft 1 19431)), 0, ((Nat.shiftLeft 1 31476) ||| (Nat.shiftLeft 1 31553))], [⟨(some 0), 5843, 0, false, 5843⟩, ⟨(some 5), 997, 0, false, 997⟩, ⟨(some 8), 36615, 1, true, 1139⟩, ⟨(some 9), 7731, 6, false, 6199⟩], 0xc00003000000000010100000000000000000002000000800000000000000000000⟩, 0⟩,
  ⟨⟨5827, 0, []⟩, ⟨5827, #v[0, 0, 0, ((Nat.shiftLeft 1 20959) ||| (Nat.shiftLeft 1 32885)), ((Nat.shiftLeft 1 14972)), ((Nat.shiftLeft 1 19300) ||| (Nat.shiftLeft 1 23195)), ((Nat.shiftLeft 1 517) ||| (Nat.shiftLeft 1 5562)), 0, 0, ((Nat.shiftLeft 1 27251)), ((Nat.shiftLeft 1 23195)), 0, 0, ((Nat.shiftLeft 1 20959)), ((Nat.shiftLeft 1 17111) ||| (Nat.shiftLeft 1 20959)), 0, ((Nat.shiftLeft 1 19300)), 0, 0, ((Nat.shiftLeft 1 19300)), ((Nat.shiftLeft 1 19300) ||| (Nat.shiftLeft 1 32885)), 0, ((Nat.shiftLeft 1 19300)), ((Nat.shiftLeft 1 12764))], [⟨(some 0), 5835, 4, true, 2101⟩, ⟨(some 2), 9176, 6, false, 1121⟩, ⟨(some 4), 6664, 0, false, 6664⟩, ⟨(some 5), 1007, 0, false, 1007⟩, ⟨(some 6), 21287, 5, true, 6287⟩], 0x40100000a0040000000200000a010000000100100000001081004018000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_92_checked : mhnbReplayRows12_92.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_92_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_92 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_92_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
