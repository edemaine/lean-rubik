module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_30 : List RawMixedReplayRow := [
  ⟨⟨996, 0, []⟩, ⟨996, #v[0, 0, ((Nat.shiftLeft 1 22854)), ((Nat.shiftLeft 1 37280)), 0, ((Nat.shiftLeft 1 17467)), 0, ((Nat.shiftLeft 1 22654) ||| (Nat.shiftLeft 1 37280)), ((Nat.shiftLeft 1 16405) ||| (Nat.shiftLeft 1 38749)), 0, 0, ((Nat.shiftLeft 1 15476)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24646)), ((Nat.shiftLeft 1 9850)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1425, 0, false, 1425⟩, ⟨(some 4), 1681, 10, false, 828⟩, ⟨(some 5), 21276, 9, true, 1916⟩, ⟨(some 8), 1073, 10, true, 1007⟩, ⟨(some 9), 32436, 7, true, 924⟩], 0x20040000000000000400000002008800000100004100000000⟩, 0⟩,
  ⟨⟨997, 0, []⟩, ⟨997, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16208)), 0, 0, 0], [⟨(some 2), 3930, 10, true, 1356⟩], 0x80000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨998, 0, []⟩, ⟨998, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24246)), 0, 0], [⟨(some 9), 32438, 7, true, 931⟩], 0x2000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨999, 0, []⟩, ⟨999, #v[0, 0, ((Nat.shiftLeft 1 18305)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18305)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1427, 0, false, 1427⟩], 0x10000000000000000000800000⟩, 0⟩,
  ⟨⟨1000, 0, []⟩, ⟨1000, #v[0, ((Nat.shiftLeft 1 232)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11012)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6634) ||| (Nat.shiftLeft 1 20795) ||| (Nat.shiftLeft 1 25826)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22030)), 0, 0], [⟨(some 0), 1423, 0, false, 1423⟩, ⟨(some 1), 15400, 11, false, 904⟩, ⟨(some 9), 32440, 7, true, 928⟩], 0x20000000000000000c00000000000002000000000000000000000001000⟩, 0⟩,
  ⟨⟨1007, 0, []⟩, ⟨1007, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17912)), 0, 0, 0, ((Nat.shiftLeft 1 9073)), 0, 0, 0, ((Nat.shiftLeft 1 19235)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28361)), 0, ((Nat.shiftLeft 1 32887))], [⟨(some 0), 1420, 4, true, 65⟩, ⟨(some 1), 15407, 11, false, 897⟩, ⟨(some 4), 1697, 10, true, 1432⟩, ⟨(some 8), 1057, 0, false, 1057⟩], 0x4001000000000000000000800000000400000000000400000000000000000000⟩, 0⟩,
  ⟨⟨1009, 0, []⟩, ⟨1009, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35887) ||| (Nat.shiftLeft 1 37460)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12631)), ((Nat.shiftLeft 1 21727))], [⟨(some 2), 3902, 6, false, 1112⟩, ⟨(some 7), 5791, 9, true, 5187⟩, ⟨(some 8), 979, 3, false, 882⟩], 0x400400000000000000000000042000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1010, 0, []⟩, ⟨1010, #v[0, ((Nat.shiftLeft 1 20017)), ((Nat.shiftLeft 1 3184)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2675)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31456)), 0, ((Nat.shiftLeft 1 34250)), 0, 0, 0, 0, 0, 0], [⟨(some 1), 15410, 6, false, 980⟩, ⟨(some 2), 3904, 10, true, 867⟩, ⟨(some 9), 32450, 6, false, 1410⟩], 0x200001000000000000000000080000000000000100004000⟩, 0⟩
]

private theorem mhnbReplayRows12_30_checked : mhnbReplayRows12_30.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_30_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_30 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_30_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
