module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_60 : List RawMixedReplayRow := [
  ⟨⟨7007, 0, []⟩, ⟨7007, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34587)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34821)), 0, 0], [⟨(some 0), 6940, 8, false, 2243⟩, ⟨(some 8), 38675, 2, false, 7647⟩], 0x10000000000000000000000000000000000004000000000000000000000⟩, 0⟩,
  ⟨⟨7015, 0, []⟩, ⟨7015, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25985)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6928, 0, false, 6928⟩], 0x8000000000000000000000000000⟩, 0⟩,
  ⟨⟨7019, 0, []⟩, ⟨7019, #v[0, 0, 0, ((Nat.shiftLeft 1 39405)), 0, ((Nat.shiftLeft 1 15054)), 0, ((Nat.shiftLeft 1 24681)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24992)), 0, 0, ((Nat.shiftLeft 1 22108)), 0, 0, 0], [⟨(some 0), 6927, 0, false, 6927⟩, ⟨(some 2), 6427, 0, false, 6427⟩, ⟨(some 5), 1925, 10, false, 184⟩, ⟨(some 7), 27149, 7, false, 6448⟩], 0x400000000100000000000000000000000000100000400020000000000⟩, 0⟩,
  ⟨⟨7027, 0, []⟩, ⟨7027, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11197)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26144)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 6419, 0, false, 6419⟩], 0x2000000000000000080000000000000000000000⟩, 0⟩,
  ⟨⟨7048, 0, []⟩, ⟨7048, #v[0, 0, 0, ((Nat.shiftLeft 1 7812) ||| (Nat.shiftLeft 1 26464)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7812)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 9381, 13, false, 185⟩], 0x2000000000000000000000000000000000004000000000⟩, 0⟩,
  ⟨⟨7049, 0, []⟩, ⟨7049, #v[0, ((Nat.shiftLeft 1 18413)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18413)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 8873, 13, false, 8085⟩, ⟨(some 6), 22163, 7, false, 5997⟩], 0x100000000000000000000000000008000⟩, 0⟩,
  ⟨⟨7115, 0, []⟩, ⟨7115, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25406) ||| (Nat.shiftLeft 1 25701)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25406)), ((Nat.shiftLeft 1 19886)), 0, 0, ((Nat.shiftLeft 1 25406)), 0, 0, 0], [⟨(some 2), 5912, 9, true, 873⟩, ⟨(some 3), 8674, 7, false, 1318⟩, ⟨(some 4), 9871, 7, false, 6356⟩, ⟨(some 7), 27293, 8, true, 2373⟩], 0x1000000001000800000000000000440000000000000000000000000000⟩, 0⟩,
  ⟨⟨7120, 0, []⟩, ⟨7120, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38219)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 38557, 15, true, 8909⟩], 0x4000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_60_checked : mhnbReplayRows11_60.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_60_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_60 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_60_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
