module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_118 : List RawMixedReplayRow := [
  ⟨⟨6989, 0, []⟩, ⟨6989, #v[0, 0, 0, ((Nat.shiftLeft 1 22457) ||| (Nat.shiftLeft 1 30168)), 0, 0, 0, ((Nat.shiftLeft 1 22457) ||| (Nat.shiftLeft 1 30683)), 0, ((Nat.shiftLeft 1 19713)), ((Nat.shiftLeft 1 15567)), ((Nat.shiftLeft 1 7481)), ((Nat.shiftLeft 1 7481)), 0, 0, 0, 0, ((Nat.shiftLeft 1 19713)), 0, 0, ((Nat.shiftLeft 1 11451) ||| (Nat.shiftLeft 1 24716)), 0, 0, ((Nat.shiftLeft 1 36096))], [⟨(some 0), 6958, 14, true, 2723⟩, ⟨(some 1), 11309, 11, false, 6949⟩, ⟨(some 9), 6617, 0, false, 6617⟩], 0x8000004040000020000000000000002004012000008080000000000800000000⟩, 0⟩,
  ⟨⟨6991, 0, []⟩, ⟨6991, #v[((Nat.shiftLeft 1 415)), 0, 0, ((Nat.shiftLeft 1 36857)), 0, 0, 0, ((Nat.shiftLeft 1 23008)), ((Nat.shiftLeft 1 1884) ||| (Nat.shiftLeft 1 23021)), 0, ((Nat.shiftLeft 1 415) ||| (Nat.shiftLeft 1 23429) ||| (Nat.shiftLeft 1 25911)), 0, 0, ((Nat.shiftLeft 1 12836)), ((Nat.shiftLeft 1 415)), 0, ((Nat.shiftLeft 1 415) ||| (Nat.shiftLeft 1 12836)), 0, 0, ((Nat.shiftLeft 1 2598) ||| (Nat.shiftLeft 1 22309)), ((Nat.shiftLeft 1 415)), 0, ((Nat.shiftLeft 1 415) ||| (Nat.shiftLeft 1 18715)), 0], [⟨(some 0), 6952, 0, false, 6952⟩, ⟨(some 1), 11311, 11, false, 6943⟩, ⟨(some 2), 6395, 0, false, 6395⟩, ⟨(some 3), 8792, 6, true, 3479⟩, ⟨(some 6), 22081, 12, true, 1927⟩, ⟨(some 7), 27169, 4, false, 2722⟩], 0x60000080300000001800002008000000228000141000000000020000000100⟩, 0⟩,
  ⟨⟨7004, 0, []⟩, ⟨7004, #v[((Nat.shiftLeft 1 13628)), 0, 0, ((Nat.shiftLeft 1 13628) ||| (Nat.shiftLeft 1 20275)), 0, 0, 0, ((Nat.shiftLeft 1 13628)), ((Nat.shiftLeft 1 13628)), 0, ((Nat.shiftLeft 1 13628)), 0, 0, ((Nat.shiftLeft 1 391) ||| (Nat.shiftLeft 1 4375) ||| (Nat.shiftLeft 1 13628)), ((Nat.shiftLeft 1 13628)), 0, ((Nat.shiftLeft 1 13628) ||| (Nat.shiftLeft 1 20275)), 0, 0, ((Nat.shiftLeft 1 13628) ||| (Nat.shiftLeft 1 18586)), ((Nat.shiftLeft 1 391) ||| (Nat.shiftLeft 1 13628) ||| (Nat.shiftLeft 1 18822)), 0, ((Nat.shiftLeft 1 1409)), 0], [⟨(some 0), 6936, 4, false, 2909⟩, ⟨(some 1), 11324, 14, true, 6943⟩, ⟨(some 2), 6386, 0, false, 6386⟩, ⟨(some 3), 8789, 0, false, 8789⟩, ⟨(some 7), 27189, 7, false, 7149⟩], 0x4000010c0300000000a0000200e000000020000082000000000001400000100⟩, 0⟩,
  ⟨⟨7007, 0, []⟩, ⟨7007, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7003)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 6620, 0, false, 6620⟩], 0x2000000000000000000000000000⟩, 0⟩,
  ⟨⟨7015, 0, []⟩, ⟨7015, #v[0, 0, 0, ((Nat.shiftLeft 1 2527) ||| (Nat.shiftLeft 1 14083)), ((Nat.shiftLeft 1 27525)), ((Nat.shiftLeft 1 2527) ||| (Nat.shiftLeft 1 14102)), 0, 0, 0, ((Nat.shiftLeft 1 9753)), ((Nat.shiftLeft 1 11263)), 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xed201d56015ff8184d), 0, ((Nat.shiftLeft 1 26870) ||| (Nat.shiftLeft 1 30493) ||| (Nat.shiftLeft 1 34585)), ((Nat.shiftLeft 1 12246))], [⟨(some 0), 6928, 0, false, 6928⟩, ⟨(some 1), 11335, 11, false, 6823⟩, ⟨(some 8), 38663, 15, false, 2387⟩, ⟨(some 9), 6661, 5, false, 5799⟩], 0x500800402000000000000000000000000000a000000000000300240400000000⟩, 0⟩,
  ⟨⟨7019, 0, []⟩, ⟨7019, #v[((Nat.shiftLeft 1 16962) ||| (Nat.shiftLeft 1 35717)), ((Nat.shiftLeft 1 19792) ||| (Nat.shiftLeft 1 32155) ||| (Nat.shiftLeft 1 38360)), ((Nat.shiftLeft 1 29536) ||| (Nat.shiftLeft 1 38360)), 0, 0, ((Nat.shiftLeft 1 30273) ||| (Nat.shiftLeft 1 34721)), 0, ((Nat.shiftLeft 1 837) ||| (Nat.shiftLeft 1 34721)), 0, 0, ((Nat.shiftLeft 1 18474)), ((Nat.shiftLeft 1 12378) ||| (Nat.shiftLeft 1 20245) ||| (Nat.shiftLeft 1 29536)), 0, ((Nat.shiftLeft 1 20486) ||| (Nat.shiftLeft 1 33505)), ((Nat.shiftLeft 1 24794)), ((Nat.shiftLeft 1 18445)), ((Nat.shiftLeft 1 8731)), ((Nat.shiftLeft 1 5313)), ((Nat.shiftLeft 1 29536)), 0, 0, (decodePositions 4 0x12bb01cd80182d02b00), ((Nat.shiftLeft 1 38172)), 0], [⟨(some 1), 11339, 7, false, 6645⟩, ⟨(some 2), 6427, 0, false, 6427⟩, ⟨(some 3), 8820, 6, false, 1117⟩, ⟨(some 4), 9429, 7, false, 2015⟩, ⟨(some 6), 22115, 8, false, 6929⟩, ⟨(some 7), 27149, 7, false, 6448⟩, ⟨(some 8), 38659, 15, false, 2291⟩], 0x2001c0000004008001002080006000160020000003000008200000040014210⟩, 0⟩,
  ⟨⟨7027, 0, []⟩, ⟨7027, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8958)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17250) ||| (Nat.shiftLeft 1 31088)), 0, ((Nat.shiftLeft 1 17250))], [⟨(some 2), 6419, 0, false, 6419⟩, ⟨(some 7), 27167, 7, false, 6419⟩], 0x10000040000000000000000000000000000000000000004000000000000000000⟩, 0⟩,
  ⟨⟨7047, 0, []⟩, ⟨7047, #v[0, 0, ((Nat.shiftLeft 1 31702)), 0, ((Nat.shiftLeft 1 5817)), 0, ((Nat.shiftLeft 1 20149)), 0, 0, 0, 0, ((Nat.shiftLeft 1 9304)), 0, 0, 0, ((Nat.shiftLeft 1 9304) ||| (Nat.shiftLeft 1 31702) ||| (Nat.shiftLeft 1 36019)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6899, 5, true, 6635⟩, ⟨(some 1), 11367, 0, true, 6635⟩], 0xc00000000008000000000000100000400000800000⟩, 0⟩
]

private theorem mhnbReplayRows12_118_checked : mhnbReplayRows12_118.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_118_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_118 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_118_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
