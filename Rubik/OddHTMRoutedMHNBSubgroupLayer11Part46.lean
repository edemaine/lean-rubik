module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_46 : List RawMixedReplayRow := [
  ⟨⟨5800, 0, []⟩, ⟨5800, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35311)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20774)), 0, 0], [⟨(some 1), 10240, 2, false, 1817⟩, ⟨(some 8), 36641, 6, false, 8819⟩], 0x20000000000000040000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5821, 0, []⟩, ⟨5821, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 28411)), 0, 0, 0, 0, 0, 0, (decodePositions 6 0x45f5874c40d5601a3082155829e9), (decodePositions 7 0x25c9c482f07f170f9fa1a30823c304695), 0, 0, (decodePositions 5 0x97270fe2e1d018346105d67), ((Nat.shiftLeft 1 23777)), 0, 0, ((Nat.shiftLeft 1 1174)), ((Nat.shiftLeft 1 1174)), ((Nat.shiftLeft 1 32677)), ((Nat.shiftLeft 1 28330)), ((Nat.shiftLeft 1 36958) ||| (Nat.shiftLeft 1 38695))], [⟨(some 0), 5840, 6, true, 1312⟩, ⟨(some 1), 10261, 2, true, 1312⟩, ⟨(some 2), 9188, 11, true, 7124⟩, ⟨(some 4), 6658, 5, false, 999⟩, ⟨(some 6), 21279, 10, false, 6945⟩, ⟨(some 8), 36613, 1, true, 1138⟩], 0xc201000080100000000240c00000206448000000000000000000400000000000⟩, 0⟩,
  ⟨⟨5828, 0, []⟩, ⟨5828, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3483)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 7751, 0, false, 7751⟩], 0x80000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5843, 0, []⟩, ⟨5843, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37762)), 0, 0, 0], [⟨(some 8), 36688, 2, true, 6880⟩], 0x2000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5848, 0, []⟩, ⟨5848, #v[0, 0, ((Nat.shiftLeft 1 27122)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5815, 9, false, 5189⟩], 0x800000⟩, 0⟩,
  ⟨⟨5854, 0, []⟩, ⟨5854, #v[0, (decodePositions 5 0x950b0dd001666824bc8281d), (decodePositions 5 0x8bb80e8301ce9c1f9f0281d), (decodePositions 9 0x834e1033c1c4cc35c5061fb0746c0cc98184182254), (decodePositions 15 0x273744cc10932b12200232b443a387e370f8281dd5c3867049790855a0fcf81e8703350), 0, (decodePositions 4 0x12954125e4140e80c04), ((Nat.shiftLeft 1 25191) ||| (Nat.shiftLeft 1 28979) ||| (Nat.shiftLeft 1 28983)), ((Nat.shiftLeft 1 12156) ||| (Nat.shiftLeft 1 27324) ||| (Nat.shiftLeft 1 28983)), (decodePositions 13 0x9a4a1220020c183eaa077570e19c1649c24bc830b605e3a0bab8173d00701), (decodePositions 6 0x3899866460899e0bdf0112a01fd7), ((Nat.shiftLeft 1 31764)), (decodePositions 7 0x232b4418307bf107e7c0b9800c5180701), ((Nat.shiftLeft 1 28983)), (decodePositions 8 0x1139420d3840cf07c540e2661c2e8313382254), ((Nat.shiftLeft 1 16806) ||| (Nat.shiftLeft 1 25769) ||| (Nat.shiftLeft 1 27278)), (decodePositions 8 0x131ba1c4dc389986e810c6de188cc24b901133), ((Nat.shiftLeft 1 11869) ||| (Nat.shiftLeft 1 33535)), (decodePositions 8 0x102b61ce9c344c8609205f840b9e814b7807af), (decodePositions 5 0x8fbd11f2c1c4dc226782254), (decodePositions 5 0x9caa11f2c1f00c389b83f04), (decodePositions 4 0x134941ea5839d38221a), ((Nat.shiftLeft 1 28979)), (decodePositions 11 0x269284a85891001060c1f5503bab870ce092f20c2d8173d00701)], [⟨(some 0), 5813, 4, true, 1987⟩, ⟨(some 1), 10294, 2, true, 1987⟩, ⟨(some 2), 9238, 14, false, 6950⟩, ⟨(some 3), 9982, 14, true, 1291⟩, ⟨(some 4), 6615, 0, false, 6615⟩, ⟨(some 5), 1050, 0, false, 1050⟩, ⟨(some 6), 21330, 2, true, 9294⟩, ⟨(some 7), 26010, 8, false, 17882⟩, ⟨(some 8), 36695, 8, true, 6401⟩, ⟨(some 9), 7725, 11, true, 6401⟩], 0x6d0008252064210a0062224143190003804084b9670040d0300027898d28204000⟩, 0⟩,
  ⟨⟨5865, 0, []⟩, ⟨5865, #v[0, 0, 0, ((Nat.shiftLeft 1 33424)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33424)), 0], [⟨(some 4), 6681, 5, false, 5919⟩], 0x80000000000000000000000000000000000000000000000000004000000000⟩, 0⟩,
  ⟨⟨5872, 0, []⟩, ⟨5872, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18343)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 7780, 7, true, 5254⟩], 0x80000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_46_checked : mhnbReplayRows11_46.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_46_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_46 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_46_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
