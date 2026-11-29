module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_130 : List RawMixedReplayRow := [
  ⟨⟨8815, 0, []⟩, ⟨8815, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15575) ||| (Nat.shiftLeft 1 23838) ||| (Nat.shiftLeft 1 28873)), 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 7 0x1c324357c8484208f9a0bad416d901893), ((Nat.shiftLeft 1 11305)), (decodePositions 4 0xf29a1c324175a82db2), 0, 0, ((Nat.shiftLeft 1 11698) ||| (Nat.shiftLeft 1 20648) ||| (Nat.shiftLeft 1 26729)), 0, 0, ((Nat.shiftLeft 1 11957) ||| (Nat.shiftLeft 1 23743) ||| (Nat.shiftLeft 1 28873)), 0], [⟨(some 0), 8128, 2, false, 7107⟩, ⟨(some 8), 39246, 1, false, 3985⟩, ⟨(some 9), 5209, 4, true, 3402⟩], 0x1808000004040000060240180800000000000000000000030100000000000000⟩, 0⟩,
  ⟨⟨8826, 0, []⟩, ⟨8826, #v[0, ((Nat.shiftLeft 1 3153)), 0, 0, ((Nat.shiftLeft 1 3153)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 3813, 10, true, 1841⟩], 0x4000000020000⟩, 0⟩,
  ⟨⟨8908, 0, []⟩, ⟨8908, #v[((Nat.shiftLeft 1 5824) ||| (Nat.shiftLeft 1 20491)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3763) ||| (Nat.shiftLeft 1 31045)), ((Nat.shiftLeft 1 7698)), ((Nat.shiftLeft 1 11133)), 0, 0, 0, 0, ((Nat.shiftLeft 1 38243)), 0, 0], [⟨(some 0), 8639, 5, true, 7427⟩, ⟨(some 1), 13996, 10, true, 5800⟩, ⟨(some 4), 6021, 1, true, 909⟩, ⟨(some 8), 39153, 6, false, 8085⟩, ⟨(some 9), 5068, 14, false, 468⟩], 0x2000000000000000404180000000000000000000000000000000000000202⟩, 0⟩,
  ⟨⟨8909, 0, []⟩, ⟨8909, #v[0, 0, 0, ((Nat.shiftLeft 1 33079)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12660)), 0, ((Nat.shiftLeft 1 12660)), 0, 0, 0, ((Nat.shiftLeft 1 20494)), ((Nat.shiftLeft 1 16875)), 0, 0, 0, 0, ((Nat.shiftLeft 1 12660)), 0, ((Nat.shiftLeft 1 12660) ||| (Nat.shiftLeft 1 20494))], [⟨(some 2), 9674, 11, true, 8946⟩, ⟨(some 4), 6020, 1, true, 884⟩, ⟨(some 8), 39152, 13, true, 7675⟩], 0x10000040000000000020004000000000010000040000000000000040000000000⟩, 0⟩,
  ⟨⟨8926, 0, []⟩, ⟨8926, #v[((Nat.shiftLeft 1 387)), 0, 0, ((Nat.shiftLeft 1 17882)), 0, ((Nat.shiftLeft 1 32011)), 0, ((Nat.shiftLeft 1 18200)), ((Nat.shiftLeft 1 14270)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14270) ||| (Nat.shiftLeft 1 34381)), 0, ((Nat.shiftLeft 1 34381)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 6016, 1, true, 904⟩, ⟨(some 5), 4027, 10, true, 1964⟩], 0x4000008000000000000000400400001000008000000040⟩, 0⟩,
  ⟨⟨8933, 0, []⟩, ⟨8933, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36149)), 0, 0, 0, 0], [⟨(some 4), 6057, 0, false, 6057⟩], 0x400000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨8935, 0, []⟩, ⟨8935, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 20140)), 0, 0, ((Nat.shiftLeft 1 23085)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16342)), 0, 0, 0, 0, 0, 0], [⟨(some 5), 4045, 0, true, 1843⟩, ⟨(some 6), 24267, 5, false, 6884⟩], 0x2000000000000000000000000001000000004000000000000⟩, 0⟩,
  ⟨⟨8938, 0, []⟩, ⟨8938, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17266)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 9649, 0, false, 9649⟩], 0x80000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_130_checked : mhnbReplayRows12_130.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_130_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_130 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_130_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
