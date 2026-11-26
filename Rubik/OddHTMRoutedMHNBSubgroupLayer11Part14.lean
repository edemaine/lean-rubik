module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_14 : List RawMixedReplayRow := [
  ⟨⟨956, 0, []⟩, ⟨956, #v[0, 0, 0, ((Nat.shiftLeft 1 15111)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15356, 11, false, 1292⟩], 0x800000000⟩, 0⟩,
  ⟨⟨970, 0, []⟩, ⟨970, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14677)), 0], [⟨(some 6), 25930, 1, false, 811⟩], 0x200000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨971, 0, []⟩, ⟨971, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33609)), 0, 0, 0, 0, 0, 0], [⟨(some 8), 1015, 0, false, 1015⟩], 0x10000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨977, 0, []⟩, ⟨977, #v[0, 0, ((Nat.shiftLeft 1 7326)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10777) ||| (Nat.shiftLeft 1 17316) ||| (Nat.shiftLeft 1 20473)), 0, 0, ((Nat.shiftLeft 1 28539)), 0, 0, 0, 0, 0], [⟨(some 1), 15377, 11, false, 785⟩, ⟨(some 8), 1022, 6, false, 896⟩], 0x100000040800000000000000000000000000000000080000000⟩, 0⟩,
  ⟨⟨980, 0, []⟩, ⟨980, #v[((Nat.shiftLeft 1 20940)), 0, 0, 0, 0, ((Nat.shiftLeft 1 19326)), 0, ((Nat.shiftLeft 1 35061)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20940)), 0, ((Nat.shiftLeft 1 19326)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20940)), 0], [⟨(some 0), 1320, 8, false, 50⟩, ⟨(some 8), 1010, 0, false, 1010⟩, ⟨(some 9), 32420, 13, false, 332⟩], 0x1000000000000000000200100000000000000000004000000100000000000400⟩, 0⟩,
  ⟨⟨996, 0, []⟩, ⟨996, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26933)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1425, 0, false, 1425⟩], 0x200000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨997, 0, []⟩, ⟨997, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16005)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15397, 2, true, 357⟩], 0x80000000000000000000⟩, 0⟩,
  ⟨⟨1004, 0, []⟩, ⟨1004, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16420)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15404, 11, false, 908⟩], 0x80000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_14_checked : mhnbReplayRows11_14.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_14_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_14 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_14_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
