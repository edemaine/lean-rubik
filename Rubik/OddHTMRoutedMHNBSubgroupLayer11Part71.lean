module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_71 : List RawMixedReplayRow := [
  ⟨⟨13727, 0, []⟩, ⟨13727, #v[0, ((Nat.shiftLeft 1 7149)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7149)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7149)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 13060, 4, true, 1449⟩], 0x100000000000000000000000000000080000000000001000⟩, 0⟩,
  ⟨⟨13746, 0, []⟩, ⟨13746, #v[0, ((Nat.shiftLeft 1 9364) ||| (Nat.shiftLeft 1 29799)), 0, 0, 0, ((Nat.shiftLeft 1 12895)), ((Nat.shiftLeft 1 23195)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23195) ||| (Nat.shiftLeft 1 28084)), 0, 0, 0, ((Nat.shiftLeft 1 9364) ||| (Nat.shiftLeft 1 29799)), 0, 0], [⟨(some 0), 13034, 6, true, 868⟩, ⟨(some 8), 13693, 3, true, 868⟩], 0x1010000000000100000000000000000000000000000080100000000101000⟩, 0⟩,
  ⟨⟨13966, 0, []⟩, ⟨13966, #v[0, ((Nat.shiftLeft 1 22033)), 0, 0, 0, ((Nat.shiftLeft 1 6949)), ((Nat.shiftLeft 1 22033)), 0, ((Nat.shiftLeft 1 28299)), 0, 0, ((Nat.shiftLeft 1 22033)), ((Nat.shiftLeft 1 30169)), 0, ((Nat.shiftLeft 1 29743)), ((Nat.shiftLeft 1 22033)), 0, ((Nat.shiftLeft 1 22033)), 0, 0, 0, ((Nat.shiftLeft 1 22033)), 0, 0], [⟨(some 2), 34887, 9, false, 14087⟩, ⟨(some 3), 37059, 12, true, 14132⟩, ⟨(some 6), 14227, 4, true, 14132⟩], 0x40000000000400001004000008010000000800000200800000000004000⟩, 0⟩,
  ⟨⟨13979, 0, []⟩, ⟨13979, #v[0, ((Nat.shiftLeft 1 12710)), 0, 0, ((Nat.shiftLeft 1 15540)), 0, ((Nat.shiftLeft 1 1197)), 0, 0, ((Nat.shiftLeft 1 8055)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26872)), 0, 0, 0, ((Nat.shiftLeft 1 26872)), 0, 0], [⟨(some 0), 13647, 12, true, 6405⟩, ⟨(some 4), 16148, 0, false, 16148⟩, ⟨(some 5), 14128, 0, false, 14128⟩], 0x100000000001000000000000000000000010000001000002000000010000⟩, 0⟩,
  ⟨⟨13986, 0, []⟩, ⟨13986, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3528)), 0, 0, 0, ((Nat.shiftLeft 1 13756) ||| (Nat.shiftLeft 1 27346)), 0, ((Nat.shiftLeft 1 3528) ||| (Nat.shiftLeft 1 19541)), 0, 0, ((Nat.shiftLeft 1 3528)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 8949, 14, false, 6105⟩, ⟨(some 2), 34855, 2, false, 19244⟩], 0x400000002000010000000000080000000000000000000⟩, 0⟩,
  ⟨⟨14009, 0, []⟩, ⟨14009, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28273)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 13614, 14, true, 1947⟩], 0x200000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨14012, 0, []⟩, ⟨14012, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 18088)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37699)), 0, 0, 0, ((Nat.shiftLeft 1 35339)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35339)), 0, 0], [⟨(some 1), 8924, 11, true, 7772⟩, ⟨(some 9), 22367, 13, false, 2015⟩], 0x2000000000000000080000000000800000000000000000000400000000000⟩, 0⟩,
  ⟨⟨14087, 0, []⟩, ⟨14087, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16950)), 0], [⟨(some 8), 13836, 3, false, 2219⟩], 0x800000000000000000000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_71_checked : mhnbReplayRows11_71.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_71_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_71 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_71_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
