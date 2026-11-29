module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_69 : List RawMixedReplayRow := [
  ⟨⟨2145, 0, []⟩, ⟨2145, #v[0, ((Nat.shiftLeft 1 695)), 0, ((Nat.shiftLeft 1 17353)), ((Nat.shiftLeft 1 29571)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 695)), 0, 0, ((Nat.shiftLeft 1 29571)), 0, ((Nat.shiftLeft 1 695)), ((Nat.shiftLeft 1 695)), 0, 0, 0, 0, ((Nat.shiftLeft 1 695))], [⟨(some 2), 922, 0, false, 922⟩, ⟨(some 7), 7178, 8, false, 755⟩], 0x10000000000004000400001000000008000000000000000000000820000080000⟩, 0⟩,
  ⟨⟨2158, 0, []⟩, ⟨2158, #v[0, 0, ((Nat.shiftLeft 1 7155)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7155)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1709, 10, true, 1312⟩], 0x10000000000000000000800000⟩, 0⟩,
  ⟨⟨2159, 0, []⟩, ⟨2159, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22482)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32309, 15, true, 12896⟩], 0x2000000000000000000000000000⟩, 0⟩,
  ⟨⟨2209, 0, []⟩, ⟨2209, #v[0, 0, ((Nat.shiftLeft 1 4685)), ((Nat.shiftLeft 1 30701)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30701)), 0, 0, 0, ((Nat.shiftLeft 1 13017)), 0, 0, 0, (decodePositions 4 0xfb3c0cb6411ed0124d), 0, 0], [⟨(some 0), 4413, 7, false, 1529⟩, ⟨(some 1), 17569, 5, false, 5372⟩, ⟨(some 8), 2179, 13, true, 32⟩, ⟨(some 9), 31249, 5, false, 9306⟩], 0x3010000000020000000000002000000000000000000000000000880000000⟩, 0⟩,
  ⟨⟨2211, 0, []⟩, ⟨2211, #v[0, ((Nat.shiftLeft 1 24022) ||| (Nat.shiftLeft 1 29679)), (decodePositions 4 0xbbac1347c1deb835da), 0, ((Nat.shiftLeft 1 24022)), 0, ((Nat.shiftLeft 1 7662) ||| (Nat.shiftLeft 1 31317)), 0, 0, 0, ((Nat.shiftLeft 1 26892) ||| (Nat.shiftLeft 1 34755)), (decodePositions 4 0xc90a1347c20d400189), ((Nat.shiftLeft 1 393) ||| (Nat.shiftLeft 1 16808) ||| (Nat.shiftLeft 1 24022)), 0, 0, ((Nat.shiftLeft 1 1798) ||| (Nat.shiftLeft 1 25733) ||| (Nat.shiftLeft 1 38583)), 0, ((Nat.shiftLeft 1 31317)), ((Nat.shiftLeft 1 2922)), ((Nat.shiftLeft 1 26892)), 0, ((Nat.shiftLeft 1 393) ||| (Nat.shiftLeft 1 2922) ||| (Nat.shiftLeft 1 19743)), 0, ((Nat.shiftLeft 1 19743) ||| (Nat.shiftLeft 1 31317))], [⟨(some 0), 4411, 12, false, 924⟩, ⟨(some 2), 2693, 10, false, 2357⟩, ⟨(some 3), 2809, 10, true, 2378⟩, ⟨(some 4), 2328, 9, true, 318⟩, ⟨(some 5), 23091, 13, false, 2026⟩, ⟨(some 6), 25251, 8, false, 954⟩, ⟨(some 7), 5073, 13, true, 3023⟩, ⟨(some 8), 2181, 13, true, 45⟩], 0x1040000c000200200080000900000020060402000000000220002000008e120000⟩, 0⟩,
  ⟨⟨2213, 0, []⟩, ⟨2213, #v[((Nat.shiftLeft 1 35320)), ((Nat.shiftLeft 1 17742) ||| (Nat.shiftLeft 1 26029)), ((Nat.shiftLeft 1 28702)), ((Nat.shiftLeft 1 25537)), ((Nat.shiftLeft 1 22866)), ((Nat.shiftLeft 1 25537) ||| (Nat.shiftLeft 1 35320)), 0, ((Nat.shiftLeft 1 2976)), 0, ((Nat.shiftLeft 1 2196)), ((Nat.shiftLeft 1 25537)), 0, ((Nat.shiftLeft 1 2560) ||| (Nat.shiftLeft 1 28702)), ((Nat.shiftLeft 1 2976)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2560)), ((Nat.shiftLeft 1 25537)), ((Nat.shiftLeft 1 25537)), ((Nat.shiftLeft 1 2560) ||| (Nat.shiftLeft 1 19413)), 0, ((Nat.shiftLeft 1 26029))], [⟨(some 1), 17573, 5, true, 7148⟩, ⟨(some 2), 2688, 6, false, 798⟩, ⟨(some 4), 2331, 0, false, 2331⟩, ⟨(some 5), 23093, 13, false, 2038⟩, ⟨(some 7), 5075, 13, true, 2291⟩], 0x10000120200401000000000000010100000100040000800001010008002004020⟩, 0⟩,
  ⟨⟨2215, 0, []⟩, ⟨2215, #v[((Nat.shiftLeft 1 33913)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27588))], [⟨(some 8), 2171, 13, true, 35⟩], 0x400000000000000000000000000000000000000000000000000000000000000200⟩, 0⟩,
  ⟨⟨2217, 0, []⟩, ⟨2217, #v[0, 0, ((Nat.shiftLeft 1 24021)), 0, 0, 0, ((Nat.shiftLeft 1 24021)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24021)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4404, 12, true, 756⟩], 0x400000000000000000000000080000000000800000⟩, 0⟩
]

private theorem mhnbReplayRows12_69_checked : mhnbReplayRows12_69.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_69_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_69 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_69_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
