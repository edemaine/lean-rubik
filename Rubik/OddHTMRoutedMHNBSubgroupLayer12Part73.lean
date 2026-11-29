module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_73 : List RawMixedReplayRow := [
  ⟨⟨2360, 0, []⟩, ⟨2360, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 37181)), 0, ((Nat.shiftLeft 1 11342)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24591)), ((Nat.shiftLeft 1 28061)), 0, 0, 0, 0, ((Nat.shiftLeft 1 9658) ||| (Nat.shiftLeft 1 11049)), 0, 0, 0, ((Nat.shiftLeft 1 24591) ||| (Nat.shiftLeft 1 37181)), 0, 0], [⟨(some 0), 4501, 10, false, 1964⟩, ⟨(some 1), 17478, 6, false, 2362⟩, ⟨(some 9), 31158, 6, true, 3406⟩], 0x30000000000300000000000004008000000000010000000200000000000⟩, 0⟩,
  ⟨⟨2362, 0, []⟩, ⟨2362, #v[0, 0, ((Nat.shiftLeft 1 25770)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25770))], [⟨(some 4), 2865, 10, true, 2711⟩, ⟨(some 5), 23242, 2, false, 7111⟩], 0x80000000000000000000000000000000000000000000000000000000008000000⟩, 0⟩,
  ⟨⟨2363, 0, []⟩, ⟨2363, #v[0, 0, ((Nat.shiftLeft 1 22671)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19726)), 0, ((Nat.shiftLeft 1 22671)), 0, ((Nat.shiftLeft 1 7552)), ((Nat.shiftLeft 1 14753)), ((Nat.shiftLeft 1 19726)), ((Nat.shiftLeft 1 20851)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 4503, 10, false, 1967⟩, ⟨(some 1), 17482, 8, false, 7027⟩, ⟨(some 2), 2267, 0, false, 2267⟩, ⟨(some 5), 23243, 4, true, 6443⟩], 0x100800810000004000020000000000000000000001000000⟩, 0⟩,
  ⟨⟨2372, 0, []⟩, ⟨2372, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17639)), 0, 0, ((Nat.shiftLeft 1 40073)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7563)), 0, 0, 0], [⟨(some 4), 2873, 10, false, 2097⟩, ⟨(some 6), 25412, 2, true, 2707⟩], 0x200000000000000000040000000080000000000000000000000000000⟩, 0⟩,
  ⟨⟨2375, 0, []⟩, ⟨2375, #v[0, ((Nat.shiftLeft 1 10697) ||| (Nat.shiftLeft 1 12558)), ((Nat.shiftLeft 1 3590) ||| (Nat.shiftLeft 1 6657)), 0, 0, 0, 0, 0, 0, (decodePositions 4 0x89b60606407df00e06), 0, ((Nat.shiftLeft 1 29345)), 0, 0, ((Nat.shiftLeft 1 29227)), ((Nat.shiftLeft 1 26182)), ((Nat.shiftLeft 1 18105)), ((Nat.shiftLeft 1 4528) ||| (Nat.shiftLeft 1 27748)), ((Nat.shiftLeft 1 14515) ||| (Nat.shiftLeft 1 21653)), 0, 0, ((Nat.shiftLeft 1 3456) ||| (Nat.shiftLeft 1 12352) ||| (Nat.shiftLeft 1 14515)), 0, ((Nat.shiftLeft 1 3590) ||| (Nat.shiftLeft 1 39537))], [⟨(some 0), 4492, 4, true, 95⟩, ⟨(some 1), 17492, 13, false, 12572⟩, ⟨(some 3), 2654, 15, true, 190⟩, ⟨(some 6), 25415, 2, true, 2711⟩, ⟨(some 8), 2596, 0, false, 2596⟩, ⟨(some 9), 31172, 13, false, 6044⟩], 0xc002400000010020201080020000000020000490000000000000000000908000⟩, 0⟩,
  ⟨⟨2376, 0, []⟩, ⟨2376, #v[0, ((Nat.shiftLeft 1 7790)), ((Nat.shiftLeft 1 18849)), 0, ((Nat.shiftLeft 1 31730)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26320) ||| (Nat.shiftLeft 1 31730) ||| (Nat.shiftLeft 1 31817)), 0, 0, ((Nat.shiftLeft 1 18910)), 0, ((Nat.shiftLeft 1 18849) ||| (Nat.shiftLeft 1 25826))], [⟨(some 0), 4484, 10, false, 2707⟩, ⟨(some 4), 2833, 12, false, 2353⟩, ⟨(some 5), 23256, 14, true, 2287⟩, ⟨(some 8), 2566, 5, true, 1366⟩, ⟨(some 9), 31194, 3, true, 1261⟩], 0xc00000100000011080000000000000000000000000000000000040000100010000⟩, 0⟩,
  ⟨⟨2377, 0, []⟩, ⟨2377, #v[0, 0, ((Nat.shiftLeft 1 24323)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17802)), 0, ((Nat.shiftLeft 1 24323)), ((Nat.shiftLeft 1 36890)), 0, 0, ((Nat.shiftLeft 1 24323)), 0, ((Nat.shiftLeft 1 22031)), ((Nat.shiftLeft 1 24323)), 0, 0, 0, 0, 0], [⟨(some 0), 4485, 0, true, 2729⟩, ⟨(some 1), 17515, 3, true, 2729⟩, ⟨(some 8), 2567, 0, true, 1977⟩, ⟨(some 9), 31195, 3, true, 1977⟩], 0x100100000800000200008002000000000000000000001000000⟩, 0⟩,
  ⟨⟨2378, 0, []⟩, ⟨2378, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 40222)), 0, 0, 0, ((Nat.shiftLeft 1 18586)), 0, 0, ((Nat.shiftLeft 1 16465)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30142)), 0, 0, ((Nat.shiftLeft 1 29842)), 0, 0, 0], [⟨(some 2), 2165, 13, true, 82⟩, ⟨(some 3), 2714, 9, false, 1038⟩, ⟨(some 5), 23258, 4, true, 5359⟩, ⟨(some 7), 5264, 11, true, 5242⟩], 0x80000002000000000000000010000000100000000010000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_73_checked : mhnbReplayRows12_73.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_73_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_73 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_73_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
