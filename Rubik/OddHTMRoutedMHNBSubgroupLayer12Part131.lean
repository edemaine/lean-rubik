module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_131 : List RawMixedReplayRow := [
  ⟨⟨8946, 0, []⟩, ⟨8946, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21436)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 825)), 0], [⟨(some 0), 8594, 4, true, 1402⟩, ⟨(some 1), 13991, 13, true, 12897⟩], 0x10000000000000000000000000000000000000000040000000000000000000⟩, 0⟩,
  ⟨⟨8951, 0, []⟩, ⟨8951, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16148))], [⟨(some 1), 13989, 6, false, 5925⟩], 0x8000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨8999, 0, []⟩, ⟨8999, #v[0, ((Nat.shiftLeft 1 5334) ||| (Nat.shiftLeft 1 9393)), 0, ((Nat.shiftLeft 1 2997)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2723)), 0, 0, ((Nat.shiftLeft 1 12377)), 0, 0, 0, ((Nat.shiftLeft 1 20160)), 0, 0, 0, 0], [⟨(some 0), 8548, 14, false, 2635⟩, ⟨(some 1), 14018, 6, false, 5187⟩, ⟨(some 8), 39198, 8, false, 9268⟩, ⟨(some 9), 5159, 13, false, 3023⟩], 0x80000000080000000400000000000000000000000000400101000⟩, 0⟩,
  ⟨⟨9029, 0, []⟩, ⟨9029, #v[0, 0, 0, ((Nat.shiftLeft 1 13832) ||| (Nat.shiftLeft 1 36366)), ((Nat.shiftLeft 1 22158)), 0, 0, ((Nat.shiftLeft 1 36366)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31583)), 0, ((Nat.shiftLeft 1 36366)), ((Nat.shiftLeft 1 26855) ||| (Nat.shiftLeft 1 33896)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33896))], [⟨(some 1), 14074, 4, false, 6877⟩, ⟨(some 2), 9750, 14, true, 1124⟩, ⟨(some 4), 6165, 0, false, 6165⟩, ⟨(some 7), 29099, 14, false, 6213⟩, ⟨(some 8), 39032, 8, false, 8427⟩], 0x400000000000000010200800008000000000000000000100000000821000000000⟩, 0⟩,
  ⟨⟨9043, 0, []⟩, ⟨9043, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13768)), 0, 0, ((Nat.shiftLeft 1 23128)), 0, 0, ((Nat.shiftLeft 1 13768) ||| (Nat.shiftLeft 1 21013)), ((Nat.shiftLeft 1 18375)), 0, 0, 0, ((Nat.shiftLeft 1 23128) ||| (Nat.shiftLeft 1 33485)), 0, 0, 0, ((Nat.shiftLeft 1 33485)), 0, ((Nat.shiftLeft 1 29576))], [⟨(some 0), 8499, 8, true, 3479⟩, ⟨(some 4), 6159, 0, false, 6159⟩, ⟨(some 5), 4148, 0, true, 1172⟩, ⟨(some 7), 29111, 7, false, 17949⟩, ⟨(some 8), 39038, 13, false, 9043⟩], 0x400000010000000002100000000020120000000200000000800000000000000000⟩, 0⟩,
  ⟨⟨9046, 0, []⟩, ⟨9046, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2672)), ((Nat.shiftLeft 1 40193)), 0, 0, 0, 0, 0], [⟨(some 0), 8501, 4, true, 921⟩, ⟨(some 1), 14083, 13, true, 12896⟩], 0x100100000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨9059, 0, []⟩, ⟨9059, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22339)), 0, ((Nat.shiftLeft 1 4450)), 0, 0, 0, ((Nat.shiftLeft 1 4450)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22339)), 0, ((Nat.shiftLeft 1 10290))], [⟨(some 8), 39008, 1, false, 5429⟩, ⟨(some 9), 5429, 0, false, 5429⟩], 0x800001000000000000000080000000000800001000000000000000000000000000⟩, 0⟩,
  ⟨⟨9114, 0, []⟩, ⟨9114, #v[((Nat.shiftLeft 1 14819)), ((Nat.shiftLeft 1 20101)), ((Nat.shiftLeft 1 17239)), (decodePositions 4 0x1123620b78147f80f4f), ((Nat.shiftLeft 1 7923)), 0, 0, ((Nat.shiftLeft 1 6796)), ((Nat.shiftLeft 1 5872) ||| (Nat.shiftLeft 1 14819) ||| (Nat.shiftLeft 1 25880)), 0, 0, ((Nat.shiftLeft 1 10807)), ((Nat.shiftLeft 1 7923)), 0, ((Nat.shiftLeft 1 14819)), 0, ((Nat.shiftLeft 1 25880) ||| (Nat.shiftLeft 1 28685)), 0, 0, ((Nat.shiftLeft 1 6796) ||| (Nat.shiftLeft 1 25880)), 0, ((Nat.shiftLeft 1 10807)), 0, 0], [⟨(some 0), 8426, 9, true, 3387⟩, ⟨(some 1), 14145, 4, false, 7115⟩, ⟨(some 8), 39081, 3, true, 6159⟩, ⟨(some 9), 5518, 5, false, 2575⟩], 0x20004080000020000080000002008000002020080000000280c01100200⟩, 0⟩
]

private theorem mhnbReplayRows12_131_checked : mhnbReplayRows12_131.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_131_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_131 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_131_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
