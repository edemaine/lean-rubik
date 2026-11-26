module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_10 : List RawMixedReplayRow := [
  ⟨⟨755, 0, []⟩, ⟨755, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34427)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 831, 0, true, 803⟩], 0x100000000000000⟩, 0⟩,
  ⟨⟨760, 0, []⟩, ⟨760, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12557)), 0, 0, 0], [⟨(some 9), 32680, 1, false, 6424⟩], 0x4000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨767, 0, []⟩, ⟨767, #v[0, ((Nat.shiftLeft 1 24582)), 0, 0, 0, 0, ((Nat.shiftLeft 1 35855)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15167, 11, false, 1089⟩], 0x100000000000002000⟩, 0⟩,
  ⟨⟨785, 0, []⟩, ⟨785, #v[0, ((Nat.shiftLeft 1 3155) ||| (Nat.shiftLeft 1 25679)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15605) ||| (Nat.shiftLeft 1 20471)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1641))], [⟨(some 3), 4978, 5, false, 1126⟩, ⟨(some 6), 26225, 3, false, 11855⟩], 0x100000000000000000000000000000000000000000000000400000000000008000⟩, 0⟩,
  ⟨⟨788, 0, []⟩, ⟨788, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28234)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 21165, 4, true, 6785⟩], 0x20000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨789, 0, []⟩, ⟨789, #v[0, 0, 0, ((Nat.shiftLeft 1 25121)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27179)), 0, 0, ((Nat.shiftLeft 1 25121)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1635)), 0], [⟨(some 2), 4139, 0, true, 1359⟩, ⟨(some 5), 21164, 6, false, 6773⟩], 0x20000000000000004000000020000000000000000000000000008000000000⟩, 0⟩,
  ⟨⟨798, 0, []⟩, ⟨798, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20141)), 0, 0, 0, 0, ((Nat.shiftLeft 1 20141)), 0, 0, 0, ((Nat.shiftLeft 1 24320)), 0, 0], [⟨(some 0), 785, 0, false, 785⟩, ⟨(some 9), 32718, 9, false, 2588⟩], 0x10000000020000000000000400000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨803, 0, []⟩, ⟨803, #v[0, ((Nat.shiftLeft 1 1980)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 783, 0, false, 783⟩], 0x1000⟩, 0⟩
]

private theorem mhnbReplayRows11_10_checked : mhnbReplayRows11_10.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_10_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_10 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_10_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
