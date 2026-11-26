module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_53 : List RawMixedReplayRow := [
  ⟨⟨6310, 0, []⟩, ⟨6310, #v[0, 0, ((Nat.shiftLeft 1 24945)), ((Nat.shiftLeft 1 11758) ||| (Nat.shiftLeft 1 32264) ||| (Nat.shiftLeft 1 32832)), 0, ((Nat.shiftLeft 1 31891) ||| (Nat.shiftLeft 1 32832) ||| (Nat.shiftLeft 1 36950)), 0, 0, ((Nat.shiftLeft 1 32000)), 0, ((Nat.shiftLeft 1 32155)), 0, 0, ((Nat.shiftLeft 1 10881) ||| (Nat.shiftLeft 1 31074) ||| (Nat.shiftLeft 1 32155)), ((Nat.shiftLeft 1 32264)), 0, 0, ((Nat.shiftLeft 1 2150)), ((Nat.shiftLeft 1 7787)), 0, 0, ((Nat.shiftLeft 1 2150) ||| (Nat.shiftLeft 1 7787)), ((Nat.shiftLeft 1 10881)), ((Nat.shiftLeft 1 30590))], [⟨(some 0), 6197, 4, true, 1379⟩, ⟨(some 1), 10631, 2, true, 1379⟩, ⟨(some 2), 9294, 0, false, 9294⟩, ⟨(some 4), 6542, 6, false, 1291⟩, ⟨(some 5), 1291, 0, false, 1291⟩, ⟨(some 7), 26442, 6, false, 9294⟩, ⟨(some 8), 36495, 1, true, 1379⟩, ⟨(some 9), 7510, 5, true, 1379⟩], 0x200400060000000200200000010080000000020004000000011000008000800000⟩, 0⟩,
  ⟨⟨6335, 0, []⟩, ⟨6335, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23817)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31811)), 0, 0], [⟨(some 0), 6172, 5, true, 1487⟩, ⟨(some 1), 10583, 1, true, 1487⟩], 0x20000000000000000400000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6346, 0, []⟩, ⟨6346, #v[0, 0, 0, ((Nat.shiftLeft 1 5740)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5740)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5740)), 0], [⟨(some 0), 6158, 6, true, 1193⟩, ⟨(some 8), 36565, 3, true, 1193⟩, ⟨(some 9), 7546, 14, false, 2039⟩], 0x1000000000000000000000000000000000000000020000000000040000000000⟩, 0⟩,
  ⟨⟨6347, 0, []⟩, ⟨6347, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37464)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 36564, 12, true, 1837⟩], 0x20000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6351, 0, []⟩, ⟨6351, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 2926)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18114)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23362))], [⟨(some 3), 9502, 5, false, 1999⟩, ⟨(some 6), 21465, 7, false, 7427⟩, ⟨(some 8), 36575, 8, true, 6281⟩], 0x100000000000000000000040000000000000000000000000000001000000000000⟩, 0⟩,
  ⟨⟨6359, 0, []⟩, ⟨6359, #v[0, 0, 0, ((Nat.shiftLeft 1 18669)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1717)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18669)), 0, 0, 0, 0, ((Nat.shiftLeft 1 18669)), 0, 0, 0, 0], [⟨(some 3), 9494, 1, true, 5189⟩, ⟨(some 4), 6575, 13, true, 1857⟩, ⟨(some 5), 1314, 0, false, 1314⟩], 0x800000000000008000000000000000100000000000004000000000⟩, 0⟩,
  ⟨⟨6389, 0, []⟩, ⟨6389, #v[((Nat.shiftLeft 1 24366)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24366)), 0, ((Nat.shiftLeft 1 24366)), 0, 0, ((Nat.shiftLeft 1 17693) ||| (Nat.shiftLeft 1 35344)), 0, 0, 0, 0], [⟨(some 2), 8786, 9, false, 1375⟩, ⟨(some 4), 7007, 0, false, 7007⟩, ⟨(some 5), 1375, 0, false, 1375⟩], 0x500000002000010000000000000000000000000000000000000020⟩, 0⟩,
  ⟨⟨6392, 0, []⟩, ⟨6392, #v[((Nat.shiftLeft 1 4955)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4955)), ((Nat.shiftLeft 1 30505)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4955)), 0, ((Nat.shiftLeft 1 4955)), 0], [⟨(some 0), 6109, 3, false, 1895⟩, ⟨(some 8), 36026, 3, false, 19098⟩], 0x800002000000000000000000900000000000000000000000000000000000200⟩, 0⟩
]

private theorem mhnbReplayRows11_53_checked : mhnbReplayRows11_53.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_53_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_53 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_53_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
