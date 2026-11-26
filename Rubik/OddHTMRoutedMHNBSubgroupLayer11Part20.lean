module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_20 : List RawMixedReplayRow := [
  ⟨⟨1247, 0, []⟩, ⟨1247, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2129)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 26492, 7, false, 6421⟩], 0x1000000000000000000000⟩, 0⟩,
  ⟨⟨1254, 0, []⟩, ⟨1254, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7906)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4270, 10, false, 1349⟩], 0x20000000000000000000000000000⟩, 0⟩,
  ⟨⟨1257, 0, []⟩, ⟨1257, #v[0, ((Nat.shiftLeft 1 35127)), 0, 0, 0, ((Nat.shiftLeft 1 22899)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 1210, 1, true, 1093⟩, ⟨(some 9), 32935, 2, true, 6229⟩], 0x10000000000200000⟩, 0⟩,
  ⟨⟨1261, 0, []⟩, ⟨1261, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32293)), 0], [⟨(some 7), 6271, 0, false, 6271⟩], 0x400000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1265, 0, []⟩, ⟨1265, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36849)), 0, 0, 0, 0], [⟨(some 3), 4506, 5, false, 1350⟩], 0x200000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1266, 0, []⟩, ⟨1266, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 605)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15666, 2, true, 1009⟩], 0x100000000000000000⟩, 0⟩,
  ⟨⟨1267, 0, []⟩, ⟨1267, #v[0, 0, 0, ((Nat.shiftLeft 1 17328)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1504, 10, false, 1457⟩], 0x4000000000⟩, 0⟩,
  ⟨⟨1268, 0, []⟩, ⟨1268, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28367)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30958)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30958)), 0], [⟨(some 0), 1152, 10, true, 318⟩, ⟨(some 2), 4257, 0, true, 3407⟩], 0x8000000000000000200000000000000020000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_20_checked : mhnbReplayRows11_20.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_20_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_20 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_20_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
