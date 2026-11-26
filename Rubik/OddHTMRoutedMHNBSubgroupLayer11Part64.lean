module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_64 : List RawMixedReplayRow := [
  ⟨⟨7772, 0, []⟩, ⟨7772, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22790)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 12764, 6, false, 7174⟩], 0x200000000000000⟩, 0⟩,
  ⟨⟨7783, 0, []⟩, ⟨7783, #v[0, 0, ((Nat.shiftLeft 1 24443)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 5865, 0, false, 5865⟩], 0x100000000⟩, 0⟩,
  ⟨⟨7850, 0, []⟩, ⟨7850, #v[0, ((Nat.shiftLeft 1 28469)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1507) ||| (Nat.shiftLeft 1 28469) ||| (Nat.shiftLeft 1 37795)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8338)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 9690, 12, false, 1402⟩, ⟨(some 9), 6425, 0, false, 6425⟩], 0x20000000000000000004000000000000000000000000001000⟩, 0⟩,
  ⟨⟨7868, 0, []⟩, ⟨7868, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5546)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14933)), 0, 0, 0, 0], [⟨(some 7), 28725, 11, false, 7653⟩], 0x2000000000000000000000000000000000000008000000000000000⟩, 0⟩,
  ⟨⟨7874, 0, []⟩, ⟨7874, #v[((Nat.shiftLeft 1 13119)), 0, 0, ((Nat.shiftLeft 1 35322)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35322)), 0, ((Nat.shiftLeft 1 5307)), 0], [⟨(some 1), 12929, 0, false, 12929⟩, ⟨(some 2), 7421, 9, false, 6223⟩, ⟨(some 8), 37770, 3, true, 2614⟩], 0x10002000000000000000000000000000000000000000000000000800000008⟩, 0⟩,
  ⟨⟨7880, 0, []⟩, ⟨7880, #v[((Nat.shiftLeft 1 37709)), 0, ((Nat.shiftLeft 1 20298)), ((Nat.shiftLeft 1 20005)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24906)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 7427, 0, false, 7427⟩, ⟨(some 3), 7208, 1, true, 171⟩], 0x8000000000000000000000001002000010⟩, 0⟩,
  ⟨⟨7888, 0, []⟩, ⟨7888, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30658)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 12934, 4, false, 7160⟩], 0x800000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7889, 0, []⟩, ⟨7889, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21680)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 7772, 0, false, 7772⟩], 0x10000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_64_checked : mhnbReplayRows11_64.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_64_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_64 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_64_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
