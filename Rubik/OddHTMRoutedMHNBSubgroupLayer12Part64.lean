module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_64 : List RawMixedReplayRow := [
  ⟨⟨2007, 0, []⟩, ⟨2007, #v[0, 0, ((Nat.shiftLeft 1 18367)), 0, ((Nat.shiftLeft 1 35377)), ((Nat.shiftLeft 1 10006)), ((Nat.shiftLeft 1 25867) ||| (Nat.shiftLeft 1 35377)), 0, ((Nat.shiftLeft 1 4050)), ((Nat.shiftLeft 1 33368)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35377)), 0, ((Nat.shiftLeft 1 1095) ||| (Nat.shiftLeft 1 22382))], [⟨(some 2), 1414, 0, false, 1414⟩, ⟨(some 4), 4342, 13, false, 53⟩, ⟨(some 5), 22153, 12, true, 1279⟩, ⟨(some 7), 7041, 5, false, 5967⟩], 0xc0000200000000000000000000000000000000100080001008002000008000000⟩, 0⟩,
  ⟨⟨2008, 0, []⟩, ⟨2008, #v[0, 0, 0, ((Nat.shiftLeft 1 21529)), 0, ((Nat.shiftLeft 1 21529)), 0, 0, ((Nat.shiftLeft 1 15631)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17056, 11, false, 5872⟩, ⟨(some 9), 32188, 7, true, 5800⟩], 0x4000000000200000800000000⟩, 0⟩,
  ⟨⟨2009, 0, []⟩, ⟨2009, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 664)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 664)), 0], [⟨(some 0), 1854, 5, true, 154⟩], 0x8000000000000000000000000000000008000000000000000000000000000⟩, 0⟩,
  ⟨⟨2012, 0, []⟩, ⟨2012, #v[0, 0, ((Nat.shiftLeft 1 23401)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32207, 12, false, 7125⟩], 0x100000000⟩, 0⟩,
  ⟨⟨2014, 0, []⟩, ⟨2014, #v[0, ((Nat.shiftLeft 1 9661)), 0, 0, ((Nat.shiftLeft 1 9715)), 0, 0, ((Nat.shiftLeft 1 31075)), 0, ((Nat.shiftLeft 1 33890)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4321)), 0, 0, ((Nat.shiftLeft 1 6132) ||| (Nat.shiftLeft 1 13929) ||| (Nat.shiftLeft 1 24358)), 0, 0, 0, 0, 0], [⟨(some 0), 1853, 4, false, 401⟩, ⟨(some 1), 17062, 7, false, 5344⟩, ⟨(some 2), 1407, 0, false, 1407⟩, ⟨(some 9), 32205, 13, false, 14009⟩], 0x180000080000000000000000010000100000040000000002000⟩, 0⟩,
  ⟨⟨2015, 0, []⟩, ⟨2015, #v[0, ((Nat.shiftLeft 1 28660)), 0, 0, ((Nat.shiftLeft 1 28660)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 3839, 10, false, 1257⟩, ⟨(some 6), 27212, 7, false, 6427⟩], 0x1000000040000⟩, 0⟩,
  ⟨⟨2022, 0, []⟩, ⟨2022, #v[0, 0, 0, ((Nat.shiftLeft 1 23674)), 0, 0, 0, ((Nat.shiftLeft 1 14554)), 0, ((Nat.shiftLeft 1 27)), 0, ((Nat.shiftLeft 1 13394)), 0, 0, 0, ((Nat.shiftLeft 1 11862) ||| (Nat.shiftLeft 1 12399)), 0, ((Nat.shiftLeft 1 11862) ||| (Nat.shiftLeft 1 37739)), ((Nat.shiftLeft 1 16839)), 0, 0, 0, 0, ((Nat.shiftLeft 1 11862))], [⟨(some 1), 17143, 8, false, 5495⟩, ⟨(some 4), 4398, 13, false, 2209⟩, ⟨(some 5), 22194, 12, false, 1855⟩, ⟨(some 7), 7060, 8, true, 2038⟩, ⟨(some 8), 3414, 0, true, 1950⟩, ⟨(some 9), 32264, 15, false, 5801⟩], 0x40000000000000101000088000000000080000800004000000000000800000000⟩, 0⟩,
  ⟨⟨2023, 0, []⟩, ⟨2023, #v[((Nat.shiftLeft 1 16417)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16417)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16417)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 3726, 6, false, 3384⟩, ⟨(some 6), 27227, 7, false, 7187⟩], 0x4000000000000000001000000000000000000010⟩, 0⟩
]

private theorem mhnbReplayRows12_64_checked : mhnbReplayRows12_64.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_64_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_64 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_64_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
