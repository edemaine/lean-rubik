module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_61 : List RawMixedReplayRow := [
  ⟨⟨7121, 0, []⟩, ⟨7121, #v[0, ((Nat.shiftLeft 1 13043)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13043)), 0, ((Nat.shiftLeft 1 13043))], [⟨(some 4), 9878, 14, true, 6164⟩, ⟨(some 5), 2105, 10, false, 2081⟩], 0x80000100000000000000000000000000000000000000000000000000000020000⟩, 0⟩,
  ⟨⟨7137, 0, []⟩, ⟨7137, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33500)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 9908, 7, false, 7772⟩], 0x1000000000000000⟩, 0⟩,
  ⟨⟨7140, 0, []⟩, ⟨7140, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27207)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 38536, 1, false, 1240⟩], 0x2000000000000000000000000⟩, 0⟩,
  ⟨⟨7142, 0, []⟩, ⟨7142, #v[0, 0, ((Nat.shiftLeft 1 6161)), 0, ((Nat.shiftLeft 1 18297) ||| (Nat.shiftLeft 1 18311)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18311)), ((Nat.shiftLeft 1 18311)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 9903, 6, false, 6335⟩, ⟨(some 5), 2052, 0, false, 2052⟩], 0x40040000000000000000004000008000000⟩, 0⟩,
  ⟨⟨7145, 0, []⟩, ⟨7145, #v[((Nat.shiftLeft 1 9440)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12971) ||| (Nat.shiftLeft 1 29793)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29793)), 0, ((Nat.shiftLeft 1 9440)), 0, 0, 0, ((Nat.shiftLeft 1 31100)), 0, ((Nat.shiftLeft 1 31100)), 0], [⟨(some 0), 6798, 6, true, 2036⟩, ⟨(some 1), 11465, 2, true, 6453⟩], 0x80000200000000002000010000000000000000000c0000000000000000002⟩, 0⟩,
  ⟨⟨7147, 0, []⟩, ⟨7147, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6826)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6107)), 0, 0], [⟨(some 0), 6795, 0, false, 6795⟩, ⟨(some 7), 27287, 12, false, 7007⟩], 0x10000000000010000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7167, 0, []⟩, ⟨7167, #v[0, 0, 0, ((Nat.shiftLeft 1 34)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29770)), 0, ((Nat.shiftLeft 1 29932)), 0], [⟨(some 1), 11487, 11, false, 7163⟩, ⟨(some 8), 38615, 7, true, 7427⟩], 0x800002000000000000000000000000000000000000000000000000800000000⟩, 0⟩,
  ⟨⟨7169, 0, []⟩, ⟨7169, #v[0, 0, ((Nat.shiftLeft 1 1477) ||| (Nat.shiftLeft 1 1917)), ((Nat.shiftLeft 1 27107)), ((Nat.shiftLeft 1 20807)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7290) ||| (Nat.shiftLeft 1 19341)), 0, ((Nat.shiftLeft 1 16837)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2533) ||| (Nat.shiftLeft 1 16837)), ((Nat.shiftLeft 1 31241)), 0, 0, 0, ((Nat.shiftLeft 1 20807))], [⟨(some 0), 6774, 5, true, 299⟩, ⟨(some 1), 11489, 11, false, 7169⟩, ⟨(some 3), 8657, 13, false, 165⟩, ⟨(some 5), 2116, 4, false, 448⟩, ⟨(some 6), 22283, 4, true, 6405⟩, ⟨(some 9), 7094, 8, true, 5854⟩], 0x20000000000090400000000000000000800000220000000000001000420000000⟩, 0⟩
]

private theorem mhnbReplayRows11_61_checked : mhnbReplayRows11_61.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_61_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_61 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_61_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
