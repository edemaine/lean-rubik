module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_15 : List RawMixedReplayRow := [
  ⟨⟨6903, 0, []⟩, ⟨6903, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6978)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 6214, 0, false, 6214⟩], 0x40000000000000000000000000⟩, 0⟩,
  ⟨⟨6928, 0, []⟩, ⟨6928, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25988)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 21922, 8, false, 6928⟩], 0x400000000000000000000000000⟩, 0⟩,
  ⟨⟨6949, 0, []⟩, ⟨6949, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18582)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 9801, 11, true, 9657⟩], 0x4000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6950, 0, []⟩, ⟨6950, #v[0, (decodePositions 8 0x106c81f1dc3cd0874dc0ded812924194500f63), (decodePositions 6 0x36b0863a80982c12b3c234d81218), 0, ((Nat.shiftLeft 1 19017) ||| (Nat.shiftLeft 1 39493)), 0, (decodePositions 5 0x7c7a0ea7018d00309f011e8), ((Nat.shiftLeft 1 10124) ||| (Nat.shiftLeft 1 36223)), 0, ((Nat.shiftLeft 1 17888)), 0, 0, (decodePositions 4 0x1318e24ac0252483249), 0, 0, ((Nat.shiftLeft 1 19158)), 0, ((Nat.shiftLeft 1 4584) ||| (Nat.shiftLeft 1 19017) ||| (Nat.shiftLeft 1 31866)), 0, 0, ((Nat.shiftLeft 1 5911) ||| (Nat.shiftLeft 1 35900)), ((Nat.shiftLeft 1 28524) ||| (Nat.shiftLeft 1 31863)), 0, ((Nat.shiftLeft 1 28074))], [⟨(some 0), 6994, 7, true, 5441⟩, ⟨(some 1), 11270, 6, true, 5441⟩, ⟨(some 8), 38342, 3, false, 6955⟩, ⟨(some 9), 6955, 0, false, 6955⟩], 0x400001002000000030000000400000206000000010004018080020200001b01000⟩, 0⟩,
  ⟨⟨6955, 0, []⟩, ⟨6955, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25520)), 0, 0], [⟨(some 0), 6987, 0, false, 6987⟩], 0x10000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6987, 0, []⟩, ⟨6987, #v[0, ((Nat.shiftLeft 1 30958)), 0, 0, ((Nat.shiftLeft 1 30958)), 0, ((Nat.shiftLeft 1 30958)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30958)), 0, ((Nat.shiftLeft 1 14548) ||| (Nat.shiftLeft 1 30958)), ((Nat.shiftLeft 1 30958)), 0, 0, ((Nat.shiftLeft 1 30958)), 0, ((Nat.shiftLeft 1 30958))], [⟨(some 1), 11307, 5, false, 6955⟩, ⟨(some 3), 8800, 4, false, 8152⟩, ⟨(some 6), 22089, 7, false, 8152⟩], 0x20000400000000400a00002000000000000000000000002000001000000008000⟩, 0⟩,
  ⟨⟨7169, 0, []⟩, ⟨7169, #v[((Nat.shiftLeft 1 28977)), ((Nat.shiftLeft 1 31237) ||| (Nat.shiftLeft 1 38827)), ((Nat.shiftLeft 1 19453)), 0, (decodePositions 5 0x7a050f4001d03007a600ade), ((Nat.shiftLeft 1 9733) ||| (Nat.shiftLeft 1 21809)), ((Nat.shiftLeft 1 38827)), ((Nat.shiftLeft 1 34122)), ((Nat.shiftLeft 1 37216)), ((Nat.shiftLeft 1 18904) ||| (Nat.shiftLeft 1 23584)), 0, ((Nat.shiftLeft 1 29574)), 0, ((Nat.shiftLeft 1 4741) ||| (Nat.shiftLeft 1 34122)), 0, 0, (decodePositions 4 0x10a941d84438b50673e), ((Nat.shiftLeft 1 23100) ||| (Nat.shiftLeft 1 32478) ||| (Nat.shiftLeft 1 32557)), 0, 0, (decodePositions 5 0x8ea710a941d8443898861ec), (decodePositions 4 0xf4001d9142e3c031db), ((Nat.shiftLeft 1 34122)), 0], [⟨(some 0), 6774, 5, true, 299⟩, ⟨(some 1), 11489, 11, false, 7169⟩, ⟨(some 2), 5996, 0, false, 5996⟩, ⟨(some 3), 8657, 13, false, 165⟩, ⟨(some 4), 9932, 1, false, 8204⟩, ⟨(some 5), 2116, 4, false, 448⟩, ⟨(some 6), 22283, 4, true, 6405⟩, ⟨(some 7), 27328, 11, false, 12928⟩, ⟨(some 9), 7094, 8, true, 5854⟩], 0x10a003c0000000b13400000002000004000104000082000302200010018008⟩, 0⟩,
  ⟨⟨7174, 0, []⟩, ⟨7174, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23596)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6773, 0, false, 6773⟩], 0x400000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_15_checked : mhnbReplayRows10_15.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_15_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_15 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_15_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
