module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_117 : List RawMixedReplayRow := [
  ⟨⟨6932, 0, []⟩, ⟨6932, #v[0, 0, ((Nat.shiftLeft 1 3072)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 6861, 11, true, 5849⟩], 0x100000000⟩, 0⟩,
  ⟨⟨6933, 0, []⟩, ⟨6933, #v[0, 0, ((Nat.shiftLeft 1 29172)), 0, 0, 0, ((Nat.shiftLeft 1 13065)), 0, 0, ((Nat.shiftLeft 1 3303) ||| (Nat.shiftLeft 1 12329) ||| (Nat.shiftLeft 1 29172)), 0, 0, ((Nat.shiftLeft 1 11251)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21729)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3303) ||| (Nat.shiftLeft 1 12329))], [⟨(some 0), 7009, 8, false, 2362⟩, ⟨(some 1), 11253, 11, false, 7125⟩, ⟨(some 4), 9784, 15, true, 6280⟩, ⟨(some 5), 1655, 0, true, 1425⟩], 0xc000000000000001000000000000020000000130000001000000000008000000⟩, 0⟩,
  ⟨⟨6943, 0, []⟩, ⟨6943, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5609)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11372) ||| (Nat.shiftLeft 1 14141)), 0, 0, 0, 0], [⟨(some 3), 9070, 3, false, 6295⟩, ⟨(some 4), 9807, 3, false, 9311⟩, ⟨(some 9), 6936, 4, false, 2909⟩], 0x8200000000000000000000000000000200000000000000000000000⟩, 0⟩,
  ⟨⟨6944, 0, []⟩, ⟨6944, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12483)), 0, 0, 0, ((Nat.shiftLeft 1 18143)), ((Nat.shiftLeft 1 12483)), 0, 0, 0, 0, 0, 0], [⟨(some 2), 6136, 1, true, 880⟩, ⟨(some 4), 9804, 11, true, 9028⟩], 0x402000000000008000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6950, 0, []⟩, ⟨6950, #v[0, ((Nat.shiftLeft 1 8750)), ((Nat.shiftLeft 1 8750) ||| (Nat.shiftLeft 1 22699)), 0, 0, 0, ((Nat.shiftLeft 1 8750)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8750)), 0, 0, ((Nat.shiftLeft 1 8750) ||| (Nat.shiftLeft 1 22699)), 0, ((Nat.shiftLeft 1 8750)), 0, 0, 0, ((Nat.shiftLeft 1 8750)), 0, ((Nat.shiftLeft 1 8750))], [⟨(some 0), 6994, 7, true, 5441⟩, ⟨(some 1), 11270, 6, true, 5441⟩], 0x8000020000000000200000c00000004000000000000000100000000001802000⟩, 0⟩,
  ⟨⟨6951, 0, []⟩, ⟨6951, #v[0, 0, 0, ((Nat.shiftLeft 1 19263)), 0, 0, 0, ((Nat.shiftLeft 1 11393)), 0, 0, ((Nat.shiftLeft 1 11393)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19263)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33276)), 0], [⟨(some 2), 6143, 1, true, 911⟩, ⟨(some 3), 9054, 6, false, 3404⟩, ⟨(some 4), 9799, 15, true, 6284⟩, ⟨(some 6), 21953, 10, false, 6663⟩], 0x80000000000000000800000000000000040000001000000000001000000000⟩, 0⟩,
  ⟨⟨6955, 0, []⟩, ⟨6955, #v[0, ((Nat.shiftLeft 1 26081)), (decodePositions 4 0x821c0c530183a83050), 0, 0, 0, ((Nat.shiftLeft 1 16654) ||| (Nat.shiftLeft 1 26081)), 0, 0, ((Nat.shiftLeft 1 12385)), 0, ((Nat.shiftLeft 1 12405) ||| (Nat.shiftLeft 1 16654)), ((Nat.shiftLeft 1 26081)), 0, 0, (decodePositions 4 0xcbc20fb90183a83050), 0, ((Nat.shiftLeft 1 26081)), (decodePositions 5 0x65e107dc80c530183a83050), 0, 0, ((Nat.shiftLeft 1 16654) ||| (Nat.shiftLeft 1 26081)), 0, ((Nat.shiftLeft 1 16654) ||| (Nat.shiftLeft 1 26081))], [⟨(some 2), 6128, 15, false, 299⟩, ⟨(some 3), 9064, 10, true, 6987⟩, ⟨(some 5), 1661, 4, false, 299⟩, ⟨(some 6), 21943, 4, true, 6987⟩, ⟨(some 7), 26999, 6, true, 7169⟩, ⟨(some 8), 38347, 9, false, 6950⟩], 0x30000200000006600800003000000010220001000000001200000000066008000⟩, 0⟩,
  ⟨⟨6987, 0, []⟩, ⟨6987, #v[((Nat.shiftLeft 1 5449)), 0, 0, ((Nat.shiftLeft 1 41) ||| (Nat.shiftLeft 1 5449) ||| (Nat.shiftLeft 1 9956)), 0, 0, 0, ((Nat.shiftLeft 1 381)), 0, ((Nat.shiftLeft 1 20284)), ((Nat.shiftLeft 1 41) ||| (Nat.shiftLeft 1 5449) ||| (Nat.shiftLeft 1 9956)), ((Nat.shiftLeft 1 5035)), ((Nat.shiftLeft 1 3291)), 0, ((Nat.shiftLeft 1 381) ||| (Nat.shiftLeft 1 5190)), 0, ((Nat.shiftLeft 1 5449)), 0, ((Nat.shiftLeft 1 5035)), ((Nat.shiftLeft 1 381) ||| (Nat.shiftLeft 1 5190)), ((Nat.shiftLeft 1 381)), 0, 0, 0], [⟨(some 0), 6955, 0, false, 6955⟩, ⟨(some 1), 11307, 5, false, 6955⟩, ⟨(some 3), 8800, 4, false, 8152⟩, ⟨(some 4), 9406, 7, true, 165⟩, ⟨(some 6), 22089, 7, false, 8152⟩, ⟨(some 7), 27177, 5, false, 6405⟩], 0x400c0400000400001800020100018800000080000000000c00000004⟩, 0⟩
]

private theorem mhnbReplayRows12_117_checked : mhnbReplayRows12_117.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_117_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_117 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_117_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
