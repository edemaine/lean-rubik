module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_72 : List RawMixedReplayRow := [
  ⟨⟨2333, 0, []⟩, ⟨2333, #v[0, ((Nat.shiftLeft 1 21978) ||| (Nat.shiftLeft 1 33344)), 0, 0, ((Nat.shiftLeft 1 32992) ||| (Nat.shiftLeft 1 39673)), 0, 0, 0, 0, ((Nat.shiftLeft 1 17401) ||| (Nat.shiftLeft 1 39092)), 0, ((Nat.shiftLeft 1 32276) ||| (Nat.shiftLeft 1 33344)), ((Nat.shiftLeft 1 17401) ||| (Nat.shiftLeft 1 39673)), 0, 0, ((Nat.shiftLeft 1 32276)), 0, 0, ((Nat.shiftLeft 1 32096)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29637))], [⟨(some 0), 4534, 0, true, 2722⟩, ⟨(some 1), 17459, 5, true, 7149⟩, ⟨(some 3), 2691, 10, false, 2381⟩, ⟨(some 6), 25373, 11, true, 955⟩, ⟨(some 8), 2543, 10, true, 2386⟩], 0x20000000000000080000000800000280028001080000000000001000000008000⟩, 0⟩,
  ⟨⟨2347, 0, []⟩, ⟨2347, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1275)), 0, 0, ((Nat.shiftLeft 1 309)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 309)), 0], [⟨(some 4), 2820, 10, false, 2066⟩, ⟨(some 5), 23227, 4, true, 6274⟩, ⟨(some 8), 2521, 0, false, 2521⟩], 0x80000000000000000000000000000000000000400000010000000000000000⟩, 0⟩,
  ⟨⟨2348, 0, []⟩, ⟨2348, #v[((Nat.shiftLeft 1 17118)), 0, 0, ((Nat.shiftLeft 1 17118)), 0, 0, ((Nat.shiftLeft 1 7483)), ((Nat.shiftLeft 1 12382)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20746)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4512, 10, true, 210⟩, ⟨(some 1), 17469, 10, true, 12897⟩, ⟨(some 9), 31149, 1, true, 6093⟩], 0x40000000000000000000000000040100000000400000002⟩, 0⟩,
  ⟨⟨2349, 0, []⟩, ⟨2349, #v[((Nat.shiftLeft 1 20215) ||| (Nat.shiftLeft 1 27776)), ((Nat.shiftLeft 1 29445) ||| (Nat.shiftLeft 1 40185)), ((Nat.shiftLeft 1 19362) ||| (Nat.shiftLeft 1 29445) ||| (Nat.shiftLeft 1 40185)), ((Nat.shiftLeft 1 2627) ||| (Nat.shiftLeft 1 26091)), ((Nat.shiftLeft 1 19362) ||| (Nat.shiftLeft 1 29445)), ((Nat.shiftLeft 1 27776)), ((Nat.shiftLeft 1 19362) ||| (Nat.shiftLeft 1 24690) ||| (Nat.shiftLeft 1 29445)), 0, ((Nat.shiftLeft 1 27776)), 0, ((Nat.shiftLeft 1 26091)), ((Nat.shiftLeft 1 40185)), ((Nat.shiftLeft 1 828) ||| (Nat.shiftLeft 1 40185)), ((Nat.shiftLeft 1 20215)), ((Nat.shiftLeft 1 15190) ||| (Nat.shiftLeft 1 26091) ||| (Nat.shiftLeft 1 27776)), 0, (decodePositions 4 0xcbd6138b01dab00a43), ((Nat.shiftLeft 1 14810) ||| (Nat.shiftLeft 1 29445)), ((Nat.shiftLeft 1 24690)), 0, ((Nat.shiftLeft 1 15190)), ((Nat.shiftLeft 1 828)), ((Nat.shiftLeft 1 36346)), ((Nat.shiftLeft 1 294) ||| (Nat.shiftLeft 1 29445))], [⟨(some 2), 2219, 0, false, 2219⟩, ⟨(some 3), 2700, 6, true, 752⟩, ⟨(some 4), 2824, 10, false, 2069⟩, ⟨(some 5), 23229, 4, true, 6083⟩, ⟨(some 6), 25389, 11, true, 929⟩, ⟨(some 9), 31148, 1, true, 6212⟩], 0x40040100800001021007000028004020040080000100001804004004018010018⟩, 0⟩,
  ⟨⟨2353, 0, []⟩, ⟨2353, #v[0, ((Nat.shiftLeft 1 6376)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37493))], [⟨(some 0), 4509, 10, true, 2097⟩, ⟨(some 3), 2640, 6, false, 78⟩], 0x20000000000000000000000000000000000000000000000000000000000001000⟩, 0⟩,
  ⟨⟨2355, 0, []⟩, ⟨2355, #v[0, ((Nat.shiftLeft 1 24296)), ((Nat.shiftLeft 1 24983)), 0, ((Nat.shiftLeft 1 24983)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 40043)), 0, 0, 0, ((Nat.shiftLeft 1 7429)), 0, 0, ((Nat.shiftLeft 1 24296) ||| (Nat.shiftLeft 1 30021)), 0, 0], [⟨(some 0), 4507, 10, true, 1916⟩, ⟨(some 4), 2860, 5, false, 2094⟩, ⟨(some 7), 5241, 11, true, 5193⟩, ⟨(some 8), 2611, 10, true, 2605⟩, ⟨(some 9), 31167, 13, false, 6035⟩], 0x2010000000800000000040000000000000000000000000020000080200000⟩, 0⟩,
  ⟨⟨2357, 0, []⟩, ⟨2357, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 17364)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19507)), ((Nat.shiftLeft 1 11083)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11083)), ((Nat.shiftLeft 1 35072)), 0, 0, 0, 0, 0], [⟨(some 0), 4510, 10, false, 2663⟩, ⟨(some 1), 17489, 12, false, 12573⟩], 0x80200000000000000008008000000000000000400000000000⟩, 0⟩,
  ⟨⟨2359, 0, []⟩, ⟨2359, #v[0, ((Nat.shiftLeft 1 14852) ||| (Nat.shiftLeft 1 35847)), (decodePositions 4 0x1323e1556c26658292c), 0, ((Nat.shiftLeft 1 21851) ||| (Nat.shiftLeft 1 27997)), 0, ((Nat.shiftLeft 1 5288) ||| (Nat.shiftLeft 1 19381) ||| (Nat.shiftLeft 1 30725)), 0, 0, ((Nat.shiftLeft 1 10540)), 0, 0, ((Nat.shiftLeft 1 18969) ||| (Nat.shiftLeft 1 21851)), 0, 0, 0, 0, ((Nat.shiftLeft 1 14852) ||| (Nat.shiftLeft 1 39747)), ((Nat.shiftLeft 1 14852) ||| (Nat.shiftLeft 1 39199)), 0, 0, ((Nat.shiftLeft 1 21851)), 0, ((Nat.shiftLeft 1 23518))], [⟨(some 2), 2263, 0, false, 2263⟩, ⟨(some 4), 2862, 14, false, 2647⟩, ⟨(some 5), 23239, 10, false, 7783⟩, ⟨(some 7), 5233, 8, false, 199⟩], 0x200000040000004008400000000000028000000100000000200010000012004000⟩, 0⟩
]

private theorem mhnbReplayRows12_72_checked : mhnbReplayRows12_72.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_72_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_72 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_72_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
