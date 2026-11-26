module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_52 : List RawMixedReplayRow := [
  ⟨⟨6229, 0, []⟩, ⟨6229, #v[0, ((Nat.shiftLeft 1 11925)), 0, 0, 0, 0, ((Nat.shiftLeft 1 19626)), 0, 0, 0, 0, ((Nat.shiftLeft 1 234)), ((Nat.shiftLeft 1 29466)), 0, 0, 0, 0, ((Nat.shiftLeft 1 27519)), 0, 0, ((Nat.shiftLeft 1 29494)), 0, 0, 0], [⟨(some 0), 6272, 6, true, 2747⟩, ⟨(some 1), 10553, 2, false, 905⟩, ⟨(some 8), 36137, 1, true, 5849⟩, ⟨(some 9), 7659, 0, false, 7659⟩], 0x40000000100000000000004800000000000000080000000000100000⟩, 0⟩,
  ⟨⟨6232, 0, []⟩, ⟨6232, #v[0, ((Nat.shiftLeft 1 23201)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32113)), ((Nat.shiftLeft 1 17600)), 0, 0, 0, ((Nat.shiftLeft 1 11769)), 0, ((Nat.shiftLeft 1 17600) ||| (Nat.shiftLeft 1 30577)), 0], [⟨(some 2), 9019, 1, true, 3766⟩, ⟨(some 4), 6923, 0, false, 6923⟩, ⟨(some 7), 26273, 15, false, 6045⟩, ⟨(some 9), 7661, 6, true, 6223⟩], 0x480001000000000010080000000000000000000000000000000000000004000⟩, 0⟩,
  ⟨⟨6271, 0, []⟩, ⟨6271, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31659)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6232, 0, false, 6232⟩], 0x200000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6273, 0, []⟩, ⟨6273, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25303)), 0, 0, 0, 0, 0, 0], [⟨(some 7), 26451, 4, false, 2721⟩], 0x8000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6281, 0, []⟩, ⟨6281, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 677)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9527, 9, false, 6239⟩], 0x1000000000000⟩, 0⟩,
  ⟨⟨6301, 0, []⟩, ⟨6301, #v[0, ((Nat.shiftLeft 1 3823) ||| (Nat.shiftLeft 1 29730)), 0, 0, 0, ((Nat.shiftLeft 1 1010) ||| (Nat.shiftLeft 1 6773) ||| (Nat.shiftLeft 1 25061)), ((Nat.shiftLeft 1 3823) ||| (Nat.shiftLeft 1 12534)), ((Nat.shiftLeft 1 1010)), 0, 0, 0, ((Nat.shiftLeft 1 3823)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1010)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1010) ||| (Nat.shiftLeft 1 21437) ||| (Nat.shiftLeft 1 24991)), ((Nat.shiftLeft 1 3823) ||| (Nat.shiftLeft 1 20651) ||| (Nat.shiftLeft 1 22833))], [⟨(some 0), 6200, 6, true, 1187⟩, ⟨(some 2), 9305, 11, true, 8565⟩, ⟨(some 3), 9548, 4, false, 8156⟩, ⟨(some 4), 6538, 7, true, 185⟩, ⟨(some 5), 1275, 4, true, 185⟩, ⟨(some 6), 21391, 7, false, 8156⟩, ⟨(some 9), 7501, 9, true, 6795⟩], 0x824280000000000000004000000000000800000000000402002c00000000008000⟩, 0⟩,
  ⟨⟨6305, 0, []⟩, ⟨6305, #v[0, 0, 0, ((Nat.shiftLeft 1 2146) ||| (Nat.shiftLeft 1 7574)), ((Nat.shiftLeft 1 32611)), 0, ((Nat.shiftLeft 1 35507)), ((Nat.shiftLeft 1 2146)), 0, 0, ((Nat.shiftLeft 1 2146) ||| (Nat.shiftLeft 1 6076)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14290)), 0, 0, ((Nat.shiftLeft 1 7574)), ((Nat.shiftLeft 1 14290)), 0, 0, 0], [⟨(some 2), 9301, 14, false, 7436⟩, ⟨(some 4), 6537, 13, true, 2015⟩, ⟨(some 5), 1276, 4, true, 184⟩, ⟨(some 8), 36500, 1, true, 1316⟩, ⟨(some 9), 7505, 11, true, 7173⟩], 0x400400000002000000000000000120000000410000020008000000000⟩, 0⟩,
  ⟨⟨6308, 0, []⟩, ⟨6308, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17923)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10626, 2, false, 781⟩], 0x200000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_52_checked : mhnbReplayRows11_52.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_52_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_52 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_52_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
