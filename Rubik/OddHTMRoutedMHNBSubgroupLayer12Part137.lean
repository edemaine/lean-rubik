module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_137 : List RawMixedReplayRow := [
  ⟨⟨12896, 0, []⟩, ⟨12896, #v[0, ((Nat.shiftLeft 1 39856)), ((Nat.shiftLeft 1 6156)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34097)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26113)), 0, ((Nat.shiftLeft 1 34097)), 0, 0, ((Nat.shiftLeft 1 15149)), 0], [⟨(some 0), 14725, 12, false, 1169⟩, ⟨(some 1), 7851, 6, false, 6079⟩, ⟨(some 4), 17829, 7, false, 8951⟩, ⟨(some 5), 13617, 12, true, 7125⟩, ⟨(some 8), 12489, 1, false, 1439⟩], 0x8000000800010000000000000000000000000200000000000000080002000⟩, 0⟩,
  ⟨⟨12897, 0, []⟩, ⟨12897, #v[0, ((Nat.shiftLeft 1 20844)), 0, 0, ((Nat.shiftLeft 1 30591)), 0, ((Nat.shiftLeft 1 8804) ||| (Nat.shiftLeft 1 8837)), 0, ((Nat.shiftLeft 1 8353) ||| (Nat.shiftLeft 1 30555) ||| (Nat.shiftLeft 1 35020)), 0, ((Nat.shiftLeft 1 14699)), 0, 0, ((Nat.shiftLeft 1 12876) ||| (Nat.shiftLeft 1 29745)), 0, 0, ((Nat.shiftLeft 1 9162)), ((Nat.shiftLeft 1 8804)), 0, ((Nat.shiftLeft 1 30749)), ((Nat.shiftLeft 1 10651)), ((Nat.shiftLeft 1 8804)), ((Nat.shiftLeft 1 10539) ||| (Nat.shiftLeft 1 29745)), 0], [⟨(some 0), 14724, 12, true, 765⟩, ⟨(some 1), 7850, 0, false, 7850⟩, ⟨(some 3), 37501, 7, false, 1148⟩, ⟨(some 6), 10796, 11, true, 1148⟩, ⟨(some 8), 12488, 6, false, 333⟩, ⟨(some 9), 21534, 14, false, 2588⟩], 0x18080021000004020000000041000001000006100002400001000000040000⟩, 0⟩,
  ⟨⟨12929, 0, []⟩, ⟨12929, #v[0, 0, 0, ((Nat.shiftLeft 1 18749) ||| (Nat.shiftLeft 1 23562)), 0, 0, ((Nat.shiftLeft 1 12421)), 0, 0, ((Nat.shiftLeft 1 7174) ||| (Nat.shiftLeft 1 12781)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 667)), 0, ((Nat.shiftLeft 1 13847) ||| (Nat.shiftLeft 1 34566) ||| (Nat.shiftLeft 1 37463)), 0, 0, 0], [⟨(some 0), 14694, 14, false, 1148⟩, ⟨(some 1), 7874, 0, false, 7874⟩, ⟨(some 8), 12558, 9, true, 2357⟩, ⟨(some 9), 21506, 10, false, 9306⟩], 0x4040000080000000000000000000001010000000100000000400000000⟩, 0⟩,
  ⟨⟨12956, 0, []⟩, ⟨12956, #v[0, 0, 0, ((Nat.shiftLeft 1 23948) ||| (Nat.shiftLeft 1 32608)), 0, 0, 0, 0, ((Nat.shiftLeft 1 37168)), ((Nat.shiftLeft 1 39360)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37168)), 0, ((Nat.shiftLeft 1 31655)), ((Nat.shiftLeft 1 14495) ||| (Nat.shiftLeft 1 29314)), 0], [⟨(some 1), 7802, 1, true, 2378⟩, ⟨(some 4), 17780, 14, true, 9306⟩, ⟨(some 5), 13586, 12, true, 9268⟩, ⟨(some 7), 11517, 0, true, 6641⟩], 0x80800000800000000000000000000000000020200000000000004000000000⟩, 0⟩,
  ⟨⟨12957, 0, []⟩, ⟨12957, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15323) ||| (Nat.shiftLeft 1 26851) ||| (Nat.shiftLeft 1 36728)), 0, 0, ((Nat.shiftLeft 1 12424) ||| (Nat.shiftLeft 1 31584)), 0, 0, ((Nat.shiftLeft 1 15323)), 0, 0], [⟨(some 0), 14665, 12, false, 1258⟩, ⟨(some 1), 7803, 15, false, 2095⟩, ⟨(some 8), 12513, 9, true, 5969⟩, ⟨(some 9), 21567, 4, true, 7865⟩], 0x20000008100000080c00000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨13709, 0, []⟩, ⟨13709, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4109)), 0, ((Nat.shiftLeft 1 7465)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15976)), 0, 0, ((Nat.shiftLeft 1 15976)), 0, 0, ((Nat.shiftLeft 1 15976)), 0, 0, 0, 0], [⟨(some 3), 37361, 4, false, 14009⟩, ⟨(some 4), 16004, 10, true, 13987⟩, ⟨(some 6), 14129, 12, false, 14009⟩], 0x200000008000000008000000000000000400000800000000000000⟩, 0⟩,
  ⟨⟨13727, 0, []⟩, ⟨13727, #v[((Nat.shiftLeft 1 27188)), ((Nat.shiftLeft 1 12635) ||| (Nat.shiftLeft 1 31069)), ((Nat.shiftLeft 1 19043)), 0, ((Nat.shiftLeft 1 12635) ||| (Nat.shiftLeft 1 31069)), ((Nat.shiftLeft 1 27188)), 0, ((Nat.shiftLeft 1 13981) ||| (Nat.shiftLeft 1 24569)), ((Nat.shiftLeft 1 27188)), ((Nat.shiftLeft 1 23199)), (decodePositions 5 0x844306d3a092780a1180e8b), 0, 0, (decodePositions 5 0x844306d3a0bf18124f00e8b), ((Nat.shiftLeft 1 27188)), 0, ((Nat.shiftLeft 1 15044)), ((Nat.shiftLeft 1 1651)), 0, (decodePositions 5 0x844307588092780a1180e8b), ((Nat.shiftLeft 1 27188)), ((Nat.shiftLeft 1 23199)), (decodePositions 8 0x108861ec8838ad8544807588092780a1180e8b), ((Nat.shiftLeft 1 707))], [⟨(some 0), 13060, 4, true, 1449⟩, ⟨(some 1), 8804, 1, true, 7412⟩, ⟨(some 4), 16001, 9, true, 11685⟩], 0x400180100200c0000200400000803000000018010020080000100600000803002⟩, 0⟩,
  ⟨⟨13746, 0, []⟩, ⟨13746, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21026) ||| (Nat.shiftLeft 1 31822)), 0, 0, ((Nat.shiftLeft 1 28155)), ((Nat.shiftLeft 1 2884)), 0, ((Nat.shiftLeft 1 7244) ||| (Nat.shiftLeft 1 31822)), (decodePositions 5 0x7f780fc0e1f128181d80b44), 0, ((Nat.shiftLeft 1 28155)), ((Nat.shiftLeft 1 2884)), 0, ((Nat.shiftLeft 1 31822)), (decodePositions 7 0x2358044ea07f780bb101501405a200313), 0, ((Nat.shiftLeft 1 7244) ||| (Nat.shiftLeft 1 30955) ||| (Nat.shiftLeft 1 31822)), 0, ((Nat.shiftLeft 1 7244))], [⟨(some 0), 13034, 6, true, 868⟩, ⟨(some 1), 8828, 11, true, 7436⟩, ⟨(some 8), 13693, 3, true, 868⟩, ⟨(some 9), 22867, 14, true, 7436⟩], 0x400001000c0c0080000200400103002000008010000000080000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_137_checked : mhnbReplayRows12_137.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_137_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_137 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_137_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
