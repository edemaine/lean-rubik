module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_94 : List RawMixedReplayRow := [
  ⟨⟨5865, 0, []⟩, ⟨5865, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38631)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 10066, 5, false, 903⟩], 0x2000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5867, 0, []⟩, ⟨5867, #v[((Nat.shiftLeft 1 28552) ||| (Nat.shiftLeft 1 40054)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28552)), ((Nat.shiftLeft 1 472) ||| (Nat.shiftLeft 1 18229) ||| (Nat.shiftLeft 1 20868)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 418) ||| (Nat.shiftLeft 1 26020)), 0, ((Nat.shiftLeft 1 12606) ||| (Nat.shiftLeft 1 12694) ||| (Nat.shiftLeft 1 13077)), 0, 0, ((Nat.shiftLeft 1 28552)), ((Nat.shiftLeft 1 28477) ||| (Nat.shiftLeft 1 28552)), 0, ((Nat.shiftLeft 1 12606) ||| (Nat.shiftLeft 1 23137)), 0], [⟨(some 0), 5799, 0, false, 5799⟩, ⟨(some 1), 10307, 11, false, 2007⟩, ⟨(some 8), 36715, 12, true, 1841⟩, ⟨(some 9), 7786, 7, true, 5495⟩], 0x18000040080000020200001800000000000004060080000000000000000204⟩, 0⟩,
  ⟨⟨5871, 0, []⟩, ⟨5871, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8563)), 0, 0, ((Nat.shiftLeft 1 1045)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24662)), 0, 0, 0], [⟨(some 1), 10311, 11, false, 2003⟩, ⟨(some 8), 36710, 8, true, 5801⟩], 0x40000000000000000000000008000002000000000000000000000000⟩, 0⟩,
  ⟨⟨5872, 0, []⟩, ⟨5872, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20209) ||| (Nat.shiftLeft 1 35412)), 0, ((Nat.shiftLeft 1 3578)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13607)), 0, 0, 0, 0], [⟨(some 9), 7780, 7, true, 5254⟩], 0x8000000000000000000000000002000008000000000000000000000⟩, 0⟩,
  ⟨⟨5873, 0, []⟩, ⟨5873, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24651)), ((Nat.shiftLeft 1 14863)), 0, ((Nat.shiftLeft 1 13861)), ((Nat.shiftLeft 1 25119)), 0, 0, ((Nat.shiftLeft 1 10869) ||| (Nat.shiftLeft 1 23923) ||| (Nat.shiftLeft 1 24651)), 0, 0, 0], [⟨(some 2), 9140, 1, false, 1868⟩, ⟨(some 7), 26032, 6, true, 6420⟩], 0x1080000000410000002004000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5876, 0, []⟩, ⟨5876, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18372))], [⟨(some 0), 5784, 9, true, 27⟩], 0x4000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5877, 0, []⟩, ⟨5877, #v[0, 0, ((Nat.shiftLeft 1 33944)), ((Nat.shiftLeft 1 38784)), 0, ((Nat.shiftLeft 1 38784)), 0, 0, ((Nat.shiftLeft 1 5405)), ((Nat.shiftLeft 1 10512) ||| (Nat.shiftLeft 1 16482)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16482)), 0, 0, 0, 0, 0], [⟨(some 2), 9136, 15, false, 1817⟩, ⟨(some 7), 26036, 6, true, 9306⟩, ⟨(some 8), 36704, 8, false, 5877⟩, ⟨(some 9), 7798, 14, false, 5511⟩], 0x200000000000000000000002802000000000400020100000000⟩, 0⟩,
  ⟨⟨5879, 0, []⟩, ⟨5879, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11927)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1366) ||| (Nat.shiftLeft 1 30699)), 0, 0, 0, 0, 0], [⟨(some 0), 5788, 5, false, 1813⟩, ⟨(some 8), 36703, 8, true, 5201⟩], 0x8000000000000000000000000000000000080000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_94_checked : mhnbReplayRows12_94.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_94_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_94 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_94_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
