module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_136 : List RawMixedReplayRow := [
  ⟨⟨12525, 0, []⟩, ⟨12525, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22425)), 0, 0], [⟨(some 8), 12938, 15, true, 7860⟩], 0x1000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨12548, 0, []⟩, ⟨12548, #v[0, ((Nat.shiftLeft 1 7188) ||| (Nat.shiftLeft 1 22023)), ((Nat.shiftLeft 1 35710)), 0, ((Nat.shiftLeft 1 6837)), ((Nat.shiftLeft 1 18686)), (decodePositions 4 0x12c9822df830b105607), 0, ((Nat.shiftLeft 1 36562)), 0, ((Nat.shiftLeft 1 36562)), ((Nat.shiftLeft 1 7188) ||| (Nat.shiftLeft 1 22023)), ((Nat.shiftLeft 1 7188) ||| (Nat.shiftLeft 1 22023)), ((Nat.shiftLeft 1 18686)), ((Nat.shiftLeft 1 18686)), ((Nat.shiftLeft 1 2915)), ((Nat.shiftLeft 1 18686)), 0, 0, 0, ((Nat.shiftLeft 1 18686)), 0, 0, ((Nat.shiftLeft 1 4824))], [⟨(some 2), 32699, 7, true, 6209⟩, ⟨(some 3), 37728, 14, true, 1346⟩, ⟨(some 6), 10365, 11, true, 1433⟩, ⟨(some 7), 11205, 11, false, 6885⟩, ⟨(some 9), 20951, 5, true, 6308⟩], 0x100000000800000000001010004040408810020001000004600800800004280000⟩, 0⟩,
  ⟨⟨12569, 0, []⟩, ⟨12569, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7192)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25887)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 32741, 6, true, 6068⟩, ⟨(some 7), 11248, 11, false, 7120⟩], 0x1000000000000000800000000000000000000000000⟩, 0⟩,
  ⟨⟨12572, 0, []⟩, ⟨12572, #v[0, (decodePositions 5 0x934c10c6e19a88320f02955), ((Nat.shiftLeft 1 12198) ||| (Nat.shiftLeft 1 19271)), 0, 0, 0, ((Nat.shiftLeft 1 34826)), 0, 0, ((Nat.shiftLeft 1 20543) ||| (Nat.shiftLeft 1 28334) ||| (Nat.shiftLeft 1 37708)), 0, ((Nat.shiftLeft 1 34826)), ((Nat.shiftLeft 1 6524) ||| (Nat.shiftLeft 1 19822)), 0, 0, 0, 0, ((Nat.shiftLeft 1 37696)), ((Nat.shiftLeft 1 37708)), ((Nat.shiftLeft 1 40052)), 0, 0, 0, 0], [⟨(some 1), 7295, 13, false, 2375⟩, ⟨(some 3), 37682, 1, false, 1346⟩, ⟨(some 8), 12912, 3, false, 2596⟩, ⟨(some 9), 20927, 9, false, 6044⟩], 0x208010000000000000210800003080000010000000000101308000⟩, 0⟩,
  ⟨⟨12574, 0, []⟩, ⟨12574, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21959)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30173)), 0, ((Nat.shiftLeft 1 25618)), 0, 0, 0, 0, 0], [⟨(some 0), 15053, 4, false, 2097⟩, ⟨(some 8), 12917, 15, true, 7862⟩], 0x8000020000000000000000000010000000000000000000000000⟩, 0⟩,
  ⟨⟨12645, 0, []⟩, ⟨12645, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14045)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20352)), 0, 0, 0, 0], [⟨(some 7), 11108, 11, false, 6788⟩], 0x2000000000000000000000000400000000000000000000000000000⟩, 0⟩,
  ⟨⟨12676, 0, []⟩, ⟨12676, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12150)), 0, 0, 0], [⟨(some 1), 7643, 15, true, 7007⟩], 0x40000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨12693, 0, []⟩, ⟨12693, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2132)), ((Nat.shiftLeft 1 31725) ||| (Nat.shiftLeft 1 38255)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 32875, 6, true, 9043⟩, ⟨(some 4), 17704, 13, true, 6160⟩, ⟨(some 5), 13412, 2, false, 6421⟩], 0x300080000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_136_checked : mhnbReplayRows12_136.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_136_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_136 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_136_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
