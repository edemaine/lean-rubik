module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_1 : List RawMixedReplayRow := [
  ⟨⟨43, 0, []⟩, ⟨43, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7231)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 99, 10, true, 53⟩], 0x1000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨45, 0, []⟩, ⟨45, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6999))], [⟨(some 7), 7988, 13, false, 956⟩], 0x200000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨46, 0, []⟩, ⟨46, #v[0, 0, 0, ((Nat.shiftLeft 1 11004)), 0, 0, 0, 0, ((Nat.shiftLeft 1 11801)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 27406, 14, false, 329⟩, ⟨(some 7), 7986, 14, true, 291⟩], 0x800000000000020000000000⟩, 0⟩,
  ⟨⟨49, 0, []⟩, ⟨49, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 25639)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6941)), 0, 0, 0, 0], [⟨(some 4), 172, 4, true, 91⟩], 0x400000000000000000000000000000000000000002000000000000⟩, 0⟩,
  ⟨⟨50, 0, []⟩, ⟨50, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3783)), 0, 0, 0, 0], [⟨(some 4), 169, 11, true, 145⟩], 0x400000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨53, 0, []⟩, ⟨53, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29492)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20579))], [⟨(some 0), 94, 0, true, 82⟩, ⟨(some 8), 4325, 10, false, 70⟩], 0x4000000000000000000000000000000000001000000000000000000000000000⟩, 0⟩,
  ⟨⟨64, 0, []⟩, ⟨64, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9440)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 30544, 2, true, 849⟩], 0x200000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨73, 0, []⟩, ⟨73, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6325)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 27433, 13, false, 2838⟩], 0x4000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_1_checked : mhnbReplayRows11_1.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_1_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_1 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_1_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
