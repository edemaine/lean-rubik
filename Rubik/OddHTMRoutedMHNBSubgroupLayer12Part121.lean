module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_121 : List RawMixedReplayRow := [
  ⟨⟨7145, 0, []⟩, ⟨7145, #v[0, 0, ((Nat.shiftLeft 1 14968)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30665)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30665))], [⟨(some 8), 38533, 1, false, 1246⟩, ⟨(some 9), 7134, 5, true, 2333⟩], 0x400000000000000000000000000000200000000000000000000000000100000000⟩, 0⟩,
  ⟨⟨7147, 0, []⟩, ⟨7147, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11573)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4161)), ((Nat.shiftLeft 1 25975)), 0, ((Nat.shiftLeft 1 10962)), 0, 0, 0, ((Nat.shiftLeft 1 10962) ||| (Nat.shiftLeft 1 25975)), 0, ((Nat.shiftLeft 1 10962))], [⟨(some 2), 5940, 6, false, 1384⟩, ⟨(some 4), 9899, 7, false, 7007⟩, ⟨(some 7), 27287, 12, false, 7007⟩], 0x40000100000000001000001040000000000000100000000000000000000000000⟩, 0⟩,
  ⟨⟨7148, 0, []⟩, ⟨7148, #v[((Nat.shiftLeft 1 23468)), ((Nat.shiftLeft 1 20271)), 0, ((Nat.shiftLeft 1 18448)), ((Nat.shiftLeft 1 20271)), 0, 0, 0, 0, ((Nat.shiftLeft 1 13249)), 0, 0, ((Nat.shiftLeft 1 12146) ||| (Nat.shiftLeft 1 23345)), 0, 0, ((Nat.shiftLeft 1 12146) ||| (Nat.shiftLeft 1 20271)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16226)), 0, ((Nat.shiftLeft 1 16226) ||| (Nat.shiftLeft 1 33330))], [⟨(some 0), 6792, 12, false, 1532⟩, ⟨(some 1), 11468, 11, false, 6812⟩, ⟨(some 3), 8706, 7, false, 1266⟩, ⟨(some 6), 22244, 10, false, 6421⟩, ⟨(some 8), 38529, 1, false, 1247⟩, ⟨(some 9), 7128, 5, true, 2213⟩], 0x100002000000000000000002000000014000001000000000000001000400008080⟩, 0⟩,
  ⟨⟨7149, 0, []⟩, ⟨7149, #v[0, ((Nat.shiftLeft 1 30530)), ((Nat.shiftLeft 1 22821)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 830)), 0, ((Nat.shiftLeft 1 38652)), ((Nat.shiftLeft 1 27634) ||| (Nat.shiftLeft 1 38964)), 0, 0, ((Nat.shiftLeft 1 18375) ||| (Nat.shiftLeft 1 25713)), 0, 0, ((Nat.shiftLeft 1 40192)), 0, 0, ((Nat.shiftLeft 1 18375)), ((Nat.shiftLeft 1 37556)), 0], [⟨(some 0), 6793, 12, false, 1892⟩, ⟨(some 1), 11469, 6, false, 6111⟩, ⟨(some 7), 27284, 15, true, 12572⟩, ⟨(some 8), 38528, 1, false, 1229⟩, ⟨(some 9), 7129, 8, false, 2722⟩], 0x401000000010000000040800000202004000010000000000000000001002000⟩, 0⟩,
  ⟨⟨7151, 0, []⟩, ⟨7151, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 30449)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13515)), 0, 0], [⟨(some 1), 11471, 11, false, 6801⟩, ⟨(some 9), 7132, 5, true, 2219⟩], 0x2000000000000000000000000000000000000000000000000400000000000⟩, 0⟩,
  ⟨⟨7163, 0, []⟩, ⟨7163, #v[0, 0, 0, ((Nat.shiftLeft 1 29135)), 0, 0, 0, 0, ((Nat.shiftLeft 1 10335)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13653)), 0], [⟨(some 1), 11483, 11, false, 7167⟩, ⟨(some 8), 38604, 2, false, 9268⟩, ⟨(some 9), 7087, 8, true, 5254⟩], 0x10000000000000000000000000000000000004000000000000040000000000⟩, 0⟩,
  ⟨⟨7167, 0, []⟩, ⟨7167, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13064)), 0, ((Nat.shiftLeft 1 5270)), 0, 0, ((Nat.shiftLeft 1 13064) ||| (Nat.shiftLeft 1 19814)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5270)), ((Nat.shiftLeft 1 7637) ||| (Nat.shiftLeft 1 37416)), 0, ((Nat.shiftLeft 1 16088)), 0, 0, 0, ((Nat.shiftLeft 1 7637))], [⟨(some 0), 6779, 14, false, 5997⟩, ⟨(some 8), 38615, 7, true, 7427⟩, ⟨(some 9), 7096, 11, true, 5800⟩], 0x4000000008000020120000000000000001800000004000020000000000000000⟩, 0⟩,
  ⟨⟨7169, 0, []⟩, ⟨7169, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 6764)), 0, 0, 0, ((Nat.shiftLeft 1 25239)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17785) ||| (Nat.shiftLeft 1 26393)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6774, 5, true, 299⟩, ⟨(some 1), 11489, 11, false, 7169⟩, ⟨(some 5), 2116, 4, false, 448⟩, ⟨(some 8), 38610, 2, false, 9294⟩], 0x80800000000000000040000000004000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_121_checked : mhnbReplayRows12_121.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_121_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_121 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_121_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
