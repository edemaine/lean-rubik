module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_44 : List RawMixedReplayRow := [
  ⟨⟨5385, 0, []⟩, ⟨5385, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25391)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 39956, 0, true, 7124⟩], 0x10000000000000000⟩, 0⟩,
  ⟨⟨5387, 0, []⟩, ⟨5387, #v[0, 0, ((Nat.shiftLeft 1 1640) ||| (Nat.shiftLeft 1 6636)), 0, 0, ((Nat.shiftLeft 1 31477)), 0, 0, ((Nat.shiftLeft 1 8699)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8699)), ((Nat.shiftLeft 1 8699)), 0, 0, 0, ((Nat.shiftLeft 1 11773)), 0, 0, ((Nat.shiftLeft 1 11773)), 0, 0], [⟨(some 0), 5679, 11, true, 5391⟩, ⟨(some 1), 11863, 6, true, 6989⟩, ⟨(some 4), 5362, 0, false, 5362⟩, ⟨(some 5), 2621, 10, true, 2381⟩, ⟨(some 8), 39955, 12, true, 1847⟩, ⟨(some 9), 8747, 7, false, 2025⟩], 0x1000000008000000000010010000000000000400000020000000001800000⟩, 0⟩,
  ⟨⟨5392, 0, []⟩, ⟨5392, #v[0, ((Nat.shiftLeft 1 35718)), 0, ((Nat.shiftLeft 1 22617)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23491)), 0, 0, ((Nat.shiftLeft 1 12662) ||| (Nat.shiftLeft 1 21514) ||| (Nat.shiftLeft 1 39969)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5671, 11, true, 5383⟩, ⟨(some 1), 11871, 6, true, 6641⟩, ⟨(some 2), 5302, 5, true, 985⟩], 0xc00000002000000000000000000000001000002000⟩, 0⟩,
  ⟨⟨5399, 0, []⟩, ⟨5399, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 20743)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 5282, 6, false, 338⟩], 0x800000000000⟩, 0⟩,
  ⟨⟨5440, 0, []⟩, ⟨5440, #v[((Nat.shiftLeft 1 9285)), ((Nat.shiftLeft 1 4462)), 0, ((Nat.shiftLeft 1 30033)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4462)), 0, 0, 0, ((Nat.shiftLeft 1 30033)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15544)), 0, 0, 0, 0], [⟨(some 2), 5447, 11, true, 5399⟩, ⟨(some 4), 5433, 0, true, 5399⟩, ⟨(some 7), 25505, 11, true, 1413⟩], 0x2000000000000000004000000000100000000000000001000010020⟩, 0⟩,
  ⟨⟨5441, 0, []⟩, ⟨5441, #v[((Nat.shiftLeft 1 20572)), 0, ((Nat.shiftLeft 1 5444)), ((Nat.shiftLeft 1 20572)), ((Nat.shiftLeft 1 5444) ||| (Nat.shiftLeft 1 39704)), ((Nat.shiftLeft 1 20572)), 0, ((Nat.shiftLeft 1 20572)), 0, ((Nat.shiftLeft 1 5444) ||| (Nat.shiftLeft 1 12113)), 0, ((Nat.shiftLeft 1 5444)), ((Nat.shiftLeft 1 5444) ||| (Nat.shiftLeft 1 10870) ||| (Nat.shiftLeft 1 12113)), ((Nat.shiftLeft 1 20572)), 0, ((Nat.shiftLeft 1 5444) ||| (Nat.shiftLeft 1 12113)), ((Nat.shiftLeft 1 20572)), 0, ((Nat.shiftLeft 1 5444) ||| (Nat.shiftLeft 1 12113) ||| (Nat.shiftLeft 1 12485)), ((Nat.shiftLeft 1 20572)), ((Nat.shiftLeft 1 20572)), 0, 0, ((Nat.shiftLeft 1 5444) ||| (Nat.shiftLeft 1 39704))], [⟨(some 2), 5446, 5, true, 1111⟩, ⟨(some 3), 5425, 0, false, 5425⟩, ⟨(some 6), 23344, 2, false, 6611⟩, ⟨(some 7), 25504, 11, true, 1312⟩, ⟨(some 8), 39760, 2, true, 6987⟩], 0x300000002004002600020012000100018100000400004000010001840004000200⟩, 0⟩,
  ⟨⟨5445, 0, []⟩, ⟨5445, #v[0, 0, ((Nat.shiftLeft 1 28879)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22841)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17519)), 0, 0, 0, ((Nat.shiftLeft 1 2389)), 0, 0], [⟨(some 8), 39764, 0, true, 7916⟩, ⟨(some 9), 9068, 11, true, 7916⟩], 0x1000000000010000000000000000800000000000000000000000100000000⟩, 0⟩,
  ⟨⟨5487, 0, []⟩, ⟨5487, #v[0, 0, ((Nat.shiftLeft 1 32977)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9978)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35357)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32977)), 0, 0], [⟨(some 1), 11959, 4, false, 6989⟩, ⟨(some 8), 39799, 8, false, 5487⟩], 0x1000000000000000000080000000000000000040000000000000080000000⟩, 0⟩
]

private theorem mhnbReplayRows11_44_checked : mhnbReplayRows11_44.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_44_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_44 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_44_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
