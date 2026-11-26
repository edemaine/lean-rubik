module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_59 : List RawMixedReplayRow := [
  ⟨⟨6928, 0, []⟩, ⟨6928, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35538)), 0, ((Nat.shiftLeft 1 29445)), 0, 0, 0, 0, 0, 0], [⟨(some 1), 11248, 11, false, 7120⟩, ⟨(some 9), 6857, 11, true, 5877⟩], 0x200080000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6944, 0, []⟩, ⟨6944, #v[0, 0, ((Nat.shiftLeft 1 1232) ||| (Nat.shiftLeft 1 10483)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10483)), 0, ((Nat.shiftLeft 1 39032)), ((Nat.shiftLeft 1 480)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 6136, 1, true, 880⟩, ⟨(some 8), 38336, 13, false, 6949⟩], 0x1080000200000000000000000000000000080000000⟩, 0⟩,
  ⟨⟨6949, 0, []⟩, ⟨6949, #v[0, ((Nat.shiftLeft 1 8056) ||| (Nat.shiftLeft 1 13972)), 0, ((Nat.shiftLeft 1 20046)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1237)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38877)), 0, ((Nat.shiftLeft 1 8056) ||| (Nat.shiftLeft 1 37782))], [⟨(some 2), 6140, 1, true, 908⟩, ⟨(some 5), 1672, 0, true, 1144⟩, ⟨(some 7), 26991, 6, true, 7121⟩, ⟨(some 8), 38341, 13, false, 6944⟩, ⟨(some 9), 6958, 14, true, 2723⟩], 0x200001000000000000000000000000008000000000000000000000008000204000⟩, 0⟩,
  ⟨⟨6950, 0, []⟩, ⟨6950, #v[((Nat.shiftLeft 1 18910)), 0, ((Nat.shiftLeft 1 17888)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1422)), 0, 0, 0], [⟨(some 0), 6994, 7, true, 5441⟩, ⟨(some 1), 11270, 6, true, 5441⟩], 0x20000000000000000000000000000000000000000000000000800004⟩, 0⟩,
  ⟨⟨6952, 0, []⟩, ⟨6952, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23426)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 21949, 3, false, 2079⟩], 0x400000000000000000000000000⟩, 0⟩,
  ⟨⟨6955, 0, []⟩, ⟨6955, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 44) ||| (Nat.shiftLeft 1 26081) ||| (Nat.shiftLeft 1 39727)), 0, ((Nat.shiftLeft 1 35300)), 0, 0, ((Nat.shiftLeft 1 44) ||| (Nat.shiftLeft 1 26081) ||| (Nat.shiftLeft 1 39727)), 0, 0, ((Nat.shiftLeft 1 5191)), 0, 0, 0, 0, ((Nat.shiftLeft 1 35300)), 0, 0, 0, ((Nat.shiftLeft 1 39727)), 0, ((Nat.shiftLeft 1 5191) ||| (Nat.shiftLeft 1 35300))], [⟨(some 4), 9813, 10, true, 7169⟩, ⟨(some 5), 1661, 4, false, 299⟩, ⟨(some 8), 38347, 9, false, 6950⟩, ⟨(some 9), 6950, 0, false, 6950⟩], 0x400002000000000010000000000000200000001100000008000044000000000000⟩, 0⟩,
  ⟨⟨6987, 0, []⟩, ⟨6987, #v[0, ((Nat.shiftLeft 1 3291)), ((Nat.shiftLeft 1 14415) ||| (Nat.shiftLeft 1 31854)), 0, ((Nat.shiftLeft 1 3291) ||| (Nat.shiftLeft 1 39643)), 0, ((Nat.shiftLeft 1 20284) ||| (Nat.shiftLeft 1 39643)), 0, 0, 0, 0, ((Nat.shiftLeft 1 14415)), 0, 0, 0, ((Nat.shiftLeft 1 39643)), 0, ((Nat.shiftLeft 1 3291) ||| (Nat.shiftLeft 1 14415)), ((Nat.shiftLeft 1 31854) ||| (Nat.shiftLeft 1 39643)), 0, 0, ((Nat.shiftLeft 1 20284)), 0, ((Nat.shiftLeft 1 20284) ||| (Nat.shiftLeft 1 39643))], [⟨(some 2), 6405, 0, false, 6405⟩, ⟨(some 4), 9406, 7, true, 165⟩, ⟨(some 5), 1971, 4, true, 165⟩, ⟨(some 7), 27177, 5, false, 6405⟩], 0x10000800000000801400004000000000200000000000005000002000050010000⟩, 0⟩,
  ⟨⟨6989, 0, []⟩, ⟨6989, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18413)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18413)), 0, 0, 0, 0], [⟨(some 9), 6617, 0, false, 6617⟩], 0x8000000000000000000000000000000000000020000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_59_checked : mhnbReplayRows11_59.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_59_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_59 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_59_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
