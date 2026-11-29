module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_100 : List RawMixedReplayRow := [
  ⟨⟨6107, 0, []⟩, ⟨6107, #v[0, 0, ((Nat.shiftLeft 1 9012)), 0, ((Nat.shiftLeft 1 9012)), 0, ((Nat.shiftLeft 1 9012)), 0, 0, ((Nat.shiftLeft 1 33055)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9012)), 0, 0, ((Nat.shiftLeft 1 21598)), 0, 0, 0, 0, 0], [⟨(some 4), 6802, 0, false, 6802⟩, ⟨(some 5), 1187, 0, false, 1187⟩], 0x800000008000000000000000100000001000002000010000000⟩, 0⟩,
  ⟨⟨6111, 0, []⟩, ⟨6111, #v[0, ((Nat.shiftLeft 1 27122)), ((Nat.shiftLeft 1 16541)), 0, ((Nat.shiftLeft 1 3193)), 0, ((Nat.shiftLeft 1 2130) ||| (Nat.shiftLeft 1 20997) ||| (Nat.shiftLeft 1 27122)), 0, ((Nat.shiftLeft 1 37950)), (decodePositions 4 0xd3e414814181900cfc), 0, ((Nat.shiftLeft 1 1345) ||| (Nat.shiftLeft 1 20997)), ((Nat.shiftLeft 1 20997)), 0, 0, ((Nat.shiftLeft 1 3193) ||| (Nat.shiftLeft 1 4146) ||| (Nat.shiftLeft 1 27122)), 0, ((Nat.shiftLeft 1 3193)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 6395, 0, false, 6395⟩, ⟨(some 2), 8901, 15, false, 1895⟩, ⟨(some 4), 6795, 0, false, 6795⟩, ⟨(some 5), 1191, 0, false, 1191⟩, ⟨(some 8), 36281, 6, false, 7149⟩], 0x1000008000000040480000300080000880004000008010000⟩, 0⟩,
  ⟨⟨6116, 0, []⟩, ⟨6116, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27851)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14669)), 0, 0, 0, 0], [⟨(some 4), 6815, 0, false, 6815⟩], 0x400000000000000000000000000000200000000000000000000000⟩, 0⟩,
  ⟨⟨6117, 0, []⟩, ⟨6117, #v[0, 0, ((Nat.shiftLeft 1 11827)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 6814, 0, false, 6814⟩], 0x8000000⟩, 0⟩,
  ⟨⟨6119, 0, []⟩, ⟨6119, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 13446)), ((Nat.shiftLeft 1 20960)), 0, 0, ((Nat.shiftLeft 1 20960)), 0, ((Nat.shiftLeft 1 20960)), 0, 0, 0, ((Nat.shiftLeft 1 1322) ||| (Nat.shiftLeft 1 15459)), 0, ((Nat.shiftLeft 1 330) ||| (Nat.shiftLeft 1 39425)), 0, 0, ((Nat.shiftLeft 1 20960)), ((Nat.shiftLeft 1 6913) ||| (Nat.shiftLeft 1 13334) ||| (Nat.shiftLeft 1 33960)), 0, ((Nat.shiftLeft 1 9153) ||| (Nat.shiftLeft 1 19311)), ((Nat.shiftLeft 1 10968))], [⟨(some 0), 6388, 5, false, 1885⟩, ⟨(some 1), 10421, 2, false, 950⟩, ⟨(some 2), 8882, 6, true, 356⟩, ⟨(some 7), 26395, 9, false, 6989⟩, ⟨(some 8), 36275, 9, false, 7913⟩, ⟨(some 9), 7316, 13, false, 3092⟩], 0x800010006040100000020400000800000000400001000000000420000000000000⟩, 0⟩,
  ⟨⟨6149, 0, []⟩, ⟨6149, #v[((Nat.shiftLeft 1 27135)), ((Nat.shiftLeft 1 2149) ||| (Nat.shiftLeft 1 20190)), ((Nat.shiftLeft 1 20190)), 0, ((Nat.shiftLeft 1 6449)), 0, ((Nat.shiftLeft 1 6449) ||| (Nat.shiftLeft 1 15334) ||| (Nat.shiftLeft 1 36947)), 0, 0, ((Nat.shiftLeft 1 8400) ||| (Nat.shiftLeft 1 34175)), 0, (decodePositions 4 0x5a3a083400c9880f9e), ((Nat.shiftLeft 1 24117) ||| (Nat.shiftLeft 1 26299)), 0, ((Nat.shiftLeft 1 27135)), ((Nat.shiftLeft 1 10672)), ((Nat.shiftLeft 1 33555)), ((Nat.shiftLeft 1 10672) ||| (Nat.shiftLeft 1 20190)), ((Nat.shiftLeft 1 20758) ||| (Nat.shiftLeft 1 36947) ||| (Nat.shiftLeft 1 38996)), 0, 0, ((Nat.shiftLeft 1 6449)), 0, ((Nat.shiftLeft 1 2149))], [⟨(some 0), 6358, 7, false, 6274⟩, ⟨(some 1), 10475, 11, false, 1839⟩, ⟨(some 2), 9030, 6, true, 1196⟩, ⟨(some 3), 9757, 15, true, 6269⟩, ⟨(some 4), 6885, 0, false, 6885⟩, ⟨(some 5), 779, 0, true, 759⟩, ⟨(some 6), 21149, 9, false, 5801⟩], 0x40000010000000904800810010000010064000600000000880000200004018020⟩, 0⟩,
  ⟨⟨6153, 0, []⟩, ⟨6153, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21345)), 0, 0, ((Nat.shiftLeft 1 30174)), 0, 0, ((Nat.shiftLeft 1 3344)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33815) ||| (Nat.shiftLeft 1 37389) ||| (Nat.shiftLeft 1 38620)), 0, 0, 0, 0], [⟨(some 0), 6348, 3, true, 2026⟩, ⟨(some 1), 10467, 11, false, 1843⟩, ⟨(some 8), 36165, 1, true, 6237⟩, ⟨(some 9), 7623, 9, true, 6927⟩], 0x8080000000000000100000000008000000040000000000000000000⟩, 0⟩,
  ⟨⟨6155, 0, []⟩, ⟨6155, #v[((Nat.shiftLeft 1 39351)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39351)), ((Nat.shiftLeft 1 19168)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19168)), 0, ((Nat.shiftLeft 1 19168)), 0, ((Nat.shiftLeft 1 39351)), 0, ((Nat.shiftLeft 1 18154)), 0, 0], [⟨(some 2), 9038, 6, true, 1199⟩, ⟨(some 7), 26213, 5, true, 6812⟩, ⟨(some 8), 36167, 9, false, 6359⟩], 0x1000002000010000040000000000000001001000000000000000000000008⟩, 0⟩
]

private theorem mhnbReplayRows12_100_checked : mhnbReplayRows12_100.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_100_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_100 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_100_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
