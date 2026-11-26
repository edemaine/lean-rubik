module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_6 : List RawMixedReplayRow := [
  ⟨⟨1449, 0, []⟩, ⟨1449, #v[((Nat.shiftLeft 1 12173) ||| (Nat.shiftLeft 1 28315)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31701)), 0, 0, ((Nat.shiftLeft 1 28471)), 0, ((Nat.shiftLeft 1 28315) ||| (Nat.shiftLeft 1 28471)), 0, 0, 0, ((Nat.shiftLeft 1 28315)), 0, 0, 0], [⟨(some 0), 1452, 0, false, 1452⟩, ⟨(some 1), 16689, 1, false, 5903⟩, ⟨(some 8), 2996, 0, false, 2996⟩], 0x20000000020200080000000400000000000000000000000000000006⟩, 0⟩,
  ⟨⟨1452, 0, []⟩, ⟨1452, #v[0, 0, 0, ((Nat.shiftLeft 1 17117)), 0, ((Nat.shiftLeft 1 38199)), 0, ((Nat.shiftLeft 1 5299) ||| (Nat.shiftLeft 1 22938)), ((Nat.shiftLeft 1 699) ||| (Nat.shiftLeft 1 17117) ||| (Nat.shiftLeft 1 33859)), ((Nat.shiftLeft 1 3992)), 0, 0, 0, ((Nat.shiftLeft 1 28701)), 0, ((Nat.shiftLeft 1 23364)), ((Nat.shiftLeft 1 699) ||| (Nat.shiftLeft 1 3457)), ((Nat.shiftLeft 1 3992)), 0, ((Nat.shiftLeft 1 34752)), ((Nat.shiftLeft 1 15393) ||| (Nat.shiftLeft 1 35973)), ((Nat.shiftLeft 1 3992)), ((Nat.shiftLeft 1 34752)), ((Nat.shiftLeft 1 3992) ||| (Nat.shiftLeft 1 23364))], [⟨(some 2), 1291, 0, false, 1291⟩, ⟨(some 4), 4555, 10, false, 1291⟩, ⟨(some 5), 21638, 9, false, 1291⟩, ⟨(some 7), 6542, 6, false, 1291⟩, ⟨(some 9), 31932, 6, false, 1449⟩], 0x80080040080800001012020000200000000000801200800008000001000000000⟩, 0⟩,
  ⟨⟨1495, 0, []⟩, ⟨1495, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 40171)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 16735, 9, false, 5217⟩], 0x10000000000000000000000000000⟩, 0⟩,
  ⟨⟨1509, 0, []⟩, ⟨1509, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22435)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4500, 10, true, 1820⟩], 0x10000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1815, 0, []⟩, ⟨1815, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3446)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32053, 4, false, 6268⟩], 0x200000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1820, 0, []⟩, ⟨1820, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34463)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 3105, 10, false, 2721⟩], 0x4000000000000000000000⟩, 0⟩,
  ⟨⟨1828, 0, []⟩, ⟨1828, #v[0, 0, ((Nat.shiftLeft 1 3946)), ((Nat.shiftLeft 1 7736) ||| (Nat.shiftLeft 1 12482)), 0, 0, 0, 0, 0, 0, (decodePositions 5 0x688a0bcbc0c308118d01e38), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12482)), 0, ((Nat.shiftLeft 1 25522)), ((Nat.shiftLeft 1 9832)), 0, 0, 0, 0], [⟨(some 0), 2039, 0, false, 2039⟩, ⟨(some 1), 16954, 14, true, 1193⟩, ⟨(some 8), 3042, 5, true, 1182⟩, ⟨(some 9), 32098, 13, true, 6797⟩], 0x40100000400000000000001018000000000000000000c80000000⟩, 0⟩,
  ⟨⟨1847, 0, []⟩, ⟨1847, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2619)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 1104, 9, true, 386⟩], 0x8000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_6_checked : mhnbReplayRows10_6.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_6_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_6 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_6_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
