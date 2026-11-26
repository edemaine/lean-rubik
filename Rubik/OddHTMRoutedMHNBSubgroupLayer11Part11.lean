module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_11 : List RawMixedReplayRow := [
  ⟨⟨810, 0, []⟩, ⟨810, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15509) ||| (Nat.shiftLeft 1 18697)), 0, 0, 0, 0], [⟨(some 2), 4194, 0, true, 1242⟩, ⟨(some 5), 21214, 2, true, 7142⟩], 0x900000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨811, 0, []⟩, ⟨811, #v[0, 0, ((Nat.shiftLeft 1 11575)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11575)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32731, 3, false, 1313⟩], 0x2000000000000000000100000000⟩, 0⟩,
  ⟨⟨850, 0, []⟩, ⟨850, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29944)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 854, 0, false, 854⟩], 0x20000000000000000000000⟩, 0⟩,
  ⟨⟨854, 0, []⟩, ⟨854, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11921)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27625)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 850, 0, false, 850⟩, ⟨(some 8), 1191, 0, false, 1191⟩], 0x10000000000000000000000000000000080000000000000000⟩, 0⟩,
  ⟨⟨857, 0, []⟩, ⟨857, #v[((Nat.shiftLeft 1 17814)), ((Nat.shiftLeft 1 5689)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17814)), ((Nat.shiftLeft 1 5689)), 0, ((Nat.shiftLeft 1 5689)), 0, ((Nat.shiftLeft 1 17814)), 0, 0, ((Nat.shiftLeft 1 17814)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3692, 13, false, 1484⟩, ⟨(some 8), 1189, 0, false, 1189⟩], 0x20000000100000010000042000000000000000000004200⟩, 0⟩,
  ⟨⟨860, 0, []⟩, ⟨860, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39998)), 0, 0, 0, 0], [⟨(some 9), 32564, 13, false, 6812⟩], 0x8000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨867, 0, []⟩, ⟨867, #v[0, ((Nat.shiftLeft 1 9131)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30348)), 0, 0, 0, 0, ((Nat.shiftLeft 1 39639)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 955, 0, false, 955⟩, ⟨(some 2), 3640, 7, false, 2248⟩, ⟨(some 4), 2068, 0, false, 2068⟩], 0x400000000000080000000000000000000000004000⟩, 0⟩,
  ⟨⟨868, 0, []⟩, ⟨868, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18673)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 1122, 0, false, 1122⟩], 0x400000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_11_checked : mhnbReplayRows11_11.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_11_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_11 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_11_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
