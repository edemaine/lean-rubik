module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_62 : List RawMixedReplayRow := [
  ⟨⟨7173, 0, []⟩, ⟨7173, #v[((Nat.shiftLeft 1 17366)), 0, ((Nat.shiftLeft 1 29672)), ((Nat.shiftLeft 1 17366) ||| (Nat.shiftLeft 1 34830)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20233)), ((Nat.shiftLeft 1 12623)), ((Nat.shiftLeft 1 29572)), ((Nat.shiftLeft 1 4676) ||| (Nat.shiftLeft 1 20233) ||| (Nat.shiftLeft 1 30997)), 0, 0, ((Nat.shiftLeft 1 20233) ||| (Nat.shiftLeft 1 30997)), ((Nat.shiftLeft 1 11704) ||| (Nat.shiftLeft 1 12623) ||| (Nat.shiftLeft 1 24493)), 0, 0, ((Nat.shiftLeft 1 20233) ||| (Nat.shiftLeft 1 30997)), ((Nat.shiftLeft 1 5375)), 0, ((Nat.shiftLeft 1 854))], [⟨(some 0), 6769, 5, true, 5333⟩, ⟨(some 1), 11493, 11, false, 7173⟩, ⟨(some 3), 8661, 13, false, 161⟩, ⟨(some 4), 9928, 7, false, 6989⟩, ⟨(some 5), 2135, 10, false, 1385⟩, ⟨(some 6), 22290, 12, false, 1894⟩, ⟨(some 9), 7083, 8, false, 1282⟩], 0x80000010010000002010800000020800480004000000000000000000c020000040⟩, 0⟩,
  ⟨⟨7399, 0, []⟩, ⟨7399, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30457)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 9544, 1, true, 7408⟩], 0x8000000000000000000000000000⟩, 0⟩,
  ⟨⟨7408, 0, []⟩, ⟨7408, #v[0, (decodePositions 6 0x4d230956c128a4219681de4012bc), (decodePositions 6 0x4a3107fb20c99813afc1dc7017a6), (decodePositions 5 0x8aae0b25a14cb428e304ef7), (decodePositions 4 0x1348c24bdc46c4851d6), ((Nat.shiftLeft 1 15262) ||| (Nat.shiftLeft 1 26854)), 0, ((Nat.shiftLeft 1 12976)), 0, (decodePositions 6 0x39d4064cc09d7e0ee3813b0017a6), ((Nat.shiftLeft 1 10893) ||| (Nat.shiftLeft 1 26854) ||| (Nat.shiftLeft 1 32698)), ((Nat.shiftLeft 1 10080) ||| (Nat.shiftLeft 1 15246) ||| (Nat.shiftLeft 1 25804)), (decodePositions 4 0xe7500ee3813b000b1a), ((Nat.shiftLeft 1 24126)), ((Nat.shiftLeft 1 14845) ||| (Nat.shiftLeft 1 32698)), (decodePositions 6 0x4d2309434125002362426b30282a), ((Nat.shiftLeft 1 20934)), (decodePositions 5 0x945211b1211ce421bd02691), (decodePositions 5 0x9434125ee2362428eb050d8), ((Nat.shiftLeft 1 2022) ||| (Nat.shiftLeft 1 20215)), ((Nat.shiftLeft 1 20215)), (decodePositions 9 0x7ea10e9c41cea0326605e5209acc1334420cc82760), 0, ((Nat.shiftLeft 1 10282))], [⟨(some 0), 9535, 0, false, 9535⟩, ⟨(some 1), 12316, 0, false, 12316⟩, ⟨(some 3), 7701, 15, false, 2073⟩, ⟨(some 5), 3088, 10, false, 1282⟩, ⟨(some 6), 20369, 2, false, 2073⟩, ⟨(some 7), 28289, 11, false, 7913⟩, ⟨(some 8), 37879, 6, false, 7412⟩, ⟨(some 9), 5884, 5, false, 1449⟩], 0x8000030300400980b01002c0481200404801842020002000006020240d81303000⟩, 0⟩,
  ⟨⟨7412, 0, []⟩, ⟨7412, #v[((Nat.shiftLeft 1 13591) ||| (Nat.shiftLeft 1 16712)), (decodePositions 5 0x561f05a020371802d6805a5), (decodePositions 7 0x23b504444883e50f8f20b40402d28023f), ((Nat.shiftLeft 1 6895) ||| (Nat.shiftLeft 1 13591)), (decodePositions 8 0x1224c222242f730454e02692045440513805a5), ((Nat.shiftLeft 1 22471)), ((Nat.shiftLeft 1 36564)), (decodePositions 5 0x8cdf0d2e615f7c2b4f055a6), (decodePositions 6 0x466f87d3a0ad3c0d6c818190110c), 0, ((Nat.shiftLeft 1 3556)), 0, (decodePositions 4 0x100aa1b8181680814cc), ((Nat.shiftLeft 1 4344) ||| (Nat.shiftLeft 1 17909) ||| (Nat.shiftLeft 1 22495)), ((Nat.shiftLeft 1 3556) ||| (Nat.shiftLeft 1 22471)), (decodePositions 8 0x107ca0bcb016808134901b8c016b402d28023f), ((Nat.shiftLeft 1 6895) ||| (Nat.shiftLeft 1 13591)), ((Nat.shiftLeft 1 4433) ||| (Nat.shiftLeft 1 4861)), ((Nat.shiftLeft 1 6914) ||| (Nat.shiftLeft 1 10002) ||| (Nat.shiftLeft 1 16587)), 0, (decodePositions 4 0xfa74173b8181902b70), (decodePositions 5 0x8ed40f8f20b40402d6805a5), ((Nat.shiftLeft 1 3556) ||| (Nat.shiftLeft 1 13469)), ((Nat.shiftLeft 1 11521) ||| (Nat.shiftLeft 1 12271))], [⟨(some 0), 9528, 4, false, 2996⟩, ⟨(some 1), 12335, 6, false, 7408⟩, ⟨(some 4), 7913, 0, false, 7913⟩, ⟨(some 5), 3092, 0, false, 3092⟩, ⟨(some 8), 37872, 1, false, 29424⟩, ⟨(some 9), 5903, 0, false, 5903⟩], 0x80480b014040008100242040d00b006020000080040680c8020040684181a01440⟩, 0⟩,
  ⟨⟨7423, 0, []⟩, ⟨7423, #v[0, 0, 0, ((Nat.shiftLeft 1 13291)), 0, ((Nat.shiftLeft 1 13291)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13291)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 7759, 8, false, 7423⟩, ⟨(some 6), 20377, 2, false, 223⟩], 0x20000000000000000000000000800010000000000⟩, 0⟩,
  ⟨⟨7427, 0, []⟩, ⟨7427, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16958)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 9519, 13, false, 8819⟩], 0x4000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7436, 0, []⟩, ⟨7436, #v[((Nat.shiftLeft 1 16463)), 0, 0, ((Nat.shiftLeft 1 16463)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16463)), 0, 0, 0, 0], [⟨(some 1), 12338, 6, false, 5356⟩], 0x80000000000000000000000000000000000000000000800000004⟩, 0⟩,
  ⟨⟨7642, 0, []⟩, ⟨7642, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13463)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 37646, 12, false, 7651⟩], 0x20000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_62_checked : mhnbReplayRows11_62.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_62_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_62 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_62_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
