module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_107 : List RawMixedReplayRow := [
  ⟨⟨6345, 0, []⟩, ⟨6345, #v[0, ((Nat.shiftLeft 1 35795) ||| (Nat.shiftLeft 1 37759)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24375) ||| (Nat.shiftLeft 1 37759)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18202)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35795))], [⟨(some 0), 6156, 9, true, 1827⟩], 0x4000000000000000100000000000000000000000000000080000000000001000⟩, 0⟩,
  ⟨⟨6347, 0, []⟩, ⟨6347, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3068)), ((Nat.shiftLeft 1 18150)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30049)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8267)), 0], [⟨(some 8), 36564, 12, true, 1837⟩, ⟨(some 9), 7547, 6, true, 6351⟩], 0x1000000000000000020000000000000000000004004000000000000000000000⟩, 0⟩,
  ⟨⟨6351, 0, []⟩, ⟨6351, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5544)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7588)), 0, ((Nat.shiftLeft 1 7588)), 0, 0, 0, ((Nat.shiftLeft 1 5544) ||| (Nat.shiftLeft 1 7588)), 0, 0, 0], [⟨(some 1), 10678, 2, true, 1867⟩, ⟨(some 8), 36575, 8, true, 6281⟩, ⟨(some 9), 7551, 15, false, 7119⟩], 0x6000000000000400080000000000000000000000020000000000000000⟩, 0⟩,
  ⟨⟨6356, 0, []⟩, ⟨6356, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29549)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 6144, 9, true, 387⟩], 0x100000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6357, 0, []⟩, ⟨6357, #v[(decodePositions 4 0xcc7a198b42d5d0593f), 0, 0, ((Nat.shiftLeft 1 22847) ||| (Nat.shiftLeft 1 23226) ||| (Nat.shiftLeft 1 26173)), 0, ((Nat.shiftLeft 1 22847) ||| (Nat.shiftLeft 1 26173)), 0, 0, ((Nat.shiftLeft 1 26157)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26173)), ((Nat.shiftLeft 1 22540)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26157) ||| (Nat.shiftLeft 1 26173)), 0, ((Nat.shiftLeft 1 22871)), 0], [⟨(some 3), 9496, 13, false, 5224⟩, ⟨(some 6), 21474, 3, true, 3476⟩, ⟨(some 9), 7557, 14, false, 6951⟩], 0x200004000000000000000020200000000000004000000020800082000000480⟩, 0⟩,
  ⟨⟨6386, 0, []⟩, ⟨6386, #v[((Nat.shiftLeft 1 22560)), ((Nat.shiftLeft 1 37165)), 0, 0, ((Nat.shiftLeft 1 27768) ||| (Nat.shiftLeft 1 29974)), ((Nat.shiftLeft 1 14082) ||| (Nat.shiftLeft 1 22560)), ((Nat.shiftLeft 1 20302)), 0, 0, ((Nat.shiftLeft 1 37165)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5239) ||| (Nat.shiftLeft 1 22560)), 0, ((Nat.shiftLeft 1 5239) ||| (Nat.shiftLeft 1 22560)), 0, ((Nat.shiftLeft 1 28790) ||| (Nat.shiftLeft 1 34617)), ((Nat.shiftLeft 1 22560)), ((Nat.shiftLeft 1 5239) ||| (Nat.shiftLeft 1 22560)), ((Nat.shiftLeft 1 27768) ||| (Nat.shiftLeft 1 29974)), ((Nat.shiftLeft 1 5239) ||| (Nat.shiftLeft 1 22560)), 0], [⟨(some 0), 6114, 14, false, 1198⟩, ⟨(some 1), 10724, 11, false, 1892⟩, ⟨(some 2), 8789, 0, false, 8789⟩, ⟨(some 7), 26576, 8, true, 12572⟩], 0x20021080100180000800002000000000000010000000100400400000001008⟩, 0⟩,
  ⟨⟨6387, 0, []⟩, ⟨6387, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 511)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 511)), 0, 0, 0, 0], [⟨(some 0), 6115, 12, true, 3045⟩], 0x40000000000000000000000000000000040000000000000000000⟩, 0⟩,
  ⟨⟨6389, 0, []⟩, ⟨6389, #v[((Nat.shiftLeft 1 19344)), ((Nat.shiftLeft 1 2816)), ((Nat.shiftLeft 1 2816)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19344)), 0, 0, 0, ((Nat.shiftLeft 1 19344)), ((Nat.shiftLeft 1 2816)), 0, ((Nat.shiftLeft 1 11508)), ((Nat.shiftLeft 1 2816)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2816))], [⟨(some 2), 8786, 9, false, 1375⟩, ⟨(some 4), 7007, 0, false, 7007⟩, ⟨(some 5), 1375, 0, false, 1375⟩, ⟨(some 7), 26579, 9, false, 7007⟩], 0x200000000000000200400020008000000000100000000000000000000002004020⟩, 0⟩
]

private theorem mhnbReplayRows12_107_checked : mhnbReplayRows12_107.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_107_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_107 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_107_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
