module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_16 : List RawMixedReplayRow := [
  ⟨⟨470, 0, []⟩, ⟨470, #v[0, ((Nat.shiftLeft 1 18002)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2086)), 0, 0, ((Nat.shiftLeft 1 7090)), ((Nat.shiftLeft 1 15175)), 0, ((Nat.shiftLeft 1 18002) ||| (Nat.shiftLeft 1 39185)), 0, 0, ((Nat.shiftLeft 1 5245)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 569)), 0, ((Nat.shiftLeft 1 39185))], [⟨(some 0), 514, 11, false, 470⟩, ⟨(some 2), 382, 11, false, 32⟩, ⟨(some 7), 8268, 15, false, 5254⟩, ⟨(some 8), 4551, 0, true, 2003⟩], 0x4001000000000000000040000000102000009000000008000000000000004000⟩, 0⟩,
  ⟨⟨471, 0, []⟩, ⟨471, #v[((Nat.shiftLeft 1 21483)), ((Nat.shiftLeft 1 31001)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31001)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 515, 11, false, 471⟩, ⟨(some 3), 414, 9, false, 150⟩, ⟨(some 9), 30709, 11, true, 3507⟩], 0x20000000000000000000000000000000000000000000001010⟩, 0⟩,
  ⟨⟨479, 0, []⟩, ⟨479, #v[((Nat.shiftLeft 1 16257)), ((Nat.shiftLeft 1 6258)), ((Nat.shiftLeft 1 18135)), 0, 0, 0, ((Nat.shiftLeft 1 11462)), ((Nat.shiftLeft 1 13800) ||| (Nat.shiftLeft 1 16993)), ((Nat.shiftLeft 1 26545)), 0, ((Nat.shiftLeft 1 13800)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29404)), ((Nat.shiftLeft 1 6159) ||| (Nat.shiftLeft 1 13800)), 0, 0, ((Nat.shiftLeft 1 13800)), 0, 0, 0, 0], [⟨(some 0), 508, 11, false, 468⟩, ⟨(some 1), 16319, 3, false, 8085⟩, ⟨(some 5), 22675, 12, false, 3447⟩, ⟨(some 8), 4543, 0, true, 1999⟩, ⟨(some 9), 30715, 2, false, 3766⟩], 0x8000000060000800000000001000004008001000000000000a00004⟩, 0⟩,
  ⟨⟨582, 0, []⟩, ⟨582, #v[0, ((Nat.shiftLeft 1 24551)), 0, 0, ((Nat.shiftLeft 1 13397)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1620) ||| (Nat.shiftLeft 1 24551)), 0, 0, ((Nat.shiftLeft 1 24551) ||| (Nat.shiftLeft 1 28555)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13397)), 0, 0, ((Nat.shiftLeft 1 24551)), 0, 0], [⟨(some 1), 16422, 3, false, 5444⟩, ⟨(some 2), 606, 11, false, 78⟩, ⟨(some 4), 78, 0, false, 78⟩, ⟨(some 5), 22896, 12, true, 2287⟩, ⟨(some 7), 8496, 4, true, 2287⟩], 0x100000000100000000000000028000000a00000000000000400000020000⟩, 0⟩,
  ⟨⟨583, 0, []⟩, ⟨583, #v[((Nat.shiftLeft 1 35019)), 0, ((Nat.shiftLeft 1 3531)), ((Nat.shiftLeft 1 4537) ||| (Nat.shiftLeft 1 10228) ||| (Nat.shiftLeft 1 15262)), ((Nat.shiftLeft 1 3531) ||| (Nat.shiftLeft 1 12222)), (decodePositions 5 0x3b9e04fe803a4802cc80392), 0, 0, ((Nat.shiftLeft 1 10228) ||| (Nat.shiftLeft 1 15262) ||| (Nat.shiftLeft 1 35019)), 0, ((Nat.shiftLeft 1 15262) ||| (Nat.shiftLeft 1 15395)), 0, 0, ((Nat.shiftLeft 1 226) ||| (Nat.shiftLeft 1 15262) ||| (Nat.shiftLeft 1 35019)), ((Nat.shiftLeft 1 15262) ||| (Nat.shiftLeft 1 35019)), ((Nat.shiftLeft 1 12222)), ((Nat.shiftLeft 1 10228)), ((Nat.shiftLeft 1 12222)), 0, (decodePositions 4 0xdd800ee7801c9000e2), ((Nat.shiftLeft 1 10228) ||| (Nat.shiftLeft 1 35019)), 0, ((Nat.shiftLeft 1 10228) ||| (Nat.shiftLeft 1 15262) ||| (Nat.shiftLeft 1 35019)), 0], [⟨(some 0), 400, 0, false, 400⟩, ⟨(some 2), 607, 11, false, 79⟩, ⟨(some 4), 79, 0, false, 79⟩, ⟨(some 7), 8497, 4, true, 2359⟩, ⟨(some 8), 4919, 0, true, 2073⟩, ⟨(some 9), 30825, 11, true, 2073⟩], 0x20000084140010002040002005000001020001280000018560001500000008⟩, 0⟩,
  ⟨⟨672, 0, []⟩, ⟨672, #v[((Nat.shiftLeft 1 25814) ||| (Nat.shiftLeft 1 28795)), 0, 0, 0, 0, ((Nat.shiftLeft 1 12314)), 0, ((Nat.shiftLeft 1 25814) ||| (Nat.shiftLeft 1 28795)), ((Nat.shiftLeft 1 3222)), ((Nat.shiftLeft 1 7002)), ((Nat.shiftLeft 1 3222) ||| (Nat.shiftLeft 1 28795)), 0, ((Nat.shiftLeft 1 7002)), ((Nat.shiftLeft 1 17611) ||| (Nat.shiftLeft 1 33217)), 0, 0, ((Nat.shiftLeft 1 25814) ||| (Nat.shiftLeft 1 28795) ||| (Nat.shiftLeft 1 33217)), ((Nat.shiftLeft 1 7002)), 0, ((Nat.shiftLeft 1 12314) ||| (Nat.shiftLeft 1 28795)), ((Nat.shiftLeft 1 25814) ||| (Nat.shiftLeft 1 28795)), ((Nat.shiftLeft 1 7002)), ((Nat.shiftLeft 1 17611) ||| (Nat.shiftLeft 1 33217)), ((Nat.shiftLeft 1 7002))], [⟨(some 2), 217, 0, false, 217⟩, ⟨(some 4), 553, 8, false, 217⟩, ⟨(some 5), 22998, 8, false, 8598⟩, ⟨(some 7), 8598, 0, false, 8598⟩, ⟨(some 8), 4994, 4, false, 308⟩, ⟨(some 9), 30930, 2, false, 308⟩], 0x81400040400c00000420000000280008000180200404000002000000000000020⟩, 0⟩,
  ⟨⟨731, 0, []⟩, ⟨731, #v[(decodePositions 13 0x8d88104b81ed942ff385d0f0a44e129e020b4029b80528009ea0033f004f9), 0, (decodePositions 5 0x94190e4ae1b5d02bbe82150), (decodePositions 4 0x12d9a1f45c2ff385872), (decodePositions 5 0x6d7409f4c0e77810a800e05), (decodePositions 12 0x104b817f9c2e87857920a8f2136b4253c0298904f5006cc40612004f9), ((Nat.shiftLeft 1 8528)), (decodePositions 14 0x46c40825c0f6ca1e9382ff385d0f0a44e129e014a0027a8042fa06cc405c20067e), ((Nat.shiftLeft 1 1721) ||| (Nat.shiftLeft 1 24551) ||| (Nat.shiftLeft 1 33072)), (decodePositions 4 0x11cc41c95c36ba011cc), (decodePositions 11 0x236a0412e059270b0e4129e01deb027a804d8006cc4027c8046e), (decodePositions 7 0x1b5d027d3039de0552e08540070280a88), ((Nat.shiftLeft 1 10903)), (decodePositions 6 0x46d40825c0b24e129e01deb027a8), (decodePositions 11 0x20970409b85fe70ba1e1703826d684bb8094f009ea0136000c24), ((Nat.shiftLeft 1 7299) ||| (Nat.shiftLeft 1 28020)), (decodePositions 10 0x475608da811b101dbd438508553f09b5a105a014a0011e4), ((Nat.shiftLeft 1 10903) ||| (Nat.shiftLeft 1 27440)), ((Nat.shiftLeft 1 9019) ||| (Nat.shiftLeft 1 11334) ||| (Nat.shiftLeft 1 31865)), (decodePositions 4 0xedea17f9c110c81b31), (decodePositions 8 0x117c21d5a0369e05fe7077ac0eee414dc018af), (decodePositions 4 0xf4841c95c36ba02150), (decodePositions 5 0x96cd0fa2e1dbd42ff381b31), (decodePositions 4 0x11cc41f1e4392b86d74)], [⟨(some 0), 735, 0, true, 731⟩, ⟨(some 1), 15131, 11, true, 731⟩, ⟨(some 7), 6125, 1, true, 902⟩, ⟨(some 8), 1379, 0, false, 1379⟩, ⟨(some 9), 32651, 1, false, 1379⟩], 0xc0981b82600c0d8010260440981b03200c0981b02402c0d00303604405c1000606⟩, 0⟩,
  ⟨⟨738, 0, []⟩, ⟨738, #v[0, ((Nat.shiftLeft 1 24652)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1669, 0, true, 1291⟩], 0x10000⟩, 0⟩
]

private theorem mhnbReplayRows12_16_checked : mhnbReplayRows12_16.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_16_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_16 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_16_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
