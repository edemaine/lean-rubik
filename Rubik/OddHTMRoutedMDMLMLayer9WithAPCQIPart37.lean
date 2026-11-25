module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_37 : List RawMixedReplayRow := [
  ⟨⟨7785, 0, []⟩,
    ⟨7785, rawLanesWithFallback 7785 0 #v[0, ((Nat.shiftLeft 1 17036) ||| (Nat.shiftLeft 1 24640) ||| (Nat.shiftLeft 1 34061)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21542)), ((Nat.shiftLeft 1 23132)), 0, 0, 0, ((Nat.shiftLeft 1 24694)), ((Nat.shiftLeft 1 24694)), 0, 0, ((Nat.shiftLeft 1 16467)), ((Nat.shiftLeft 1 33577)), ((Nat.shiftLeft 1 17036) ||| (Nat.shiftLeft 1 21542)), ((Nat.shiftLeft 1 34061)), 0, ((Nat.shiftLeft 1 33796)), 0, 0, 0], [⟨(some 0), 9756, 11, true, 9268⟩, ⟨(some 2), 7809, 15, true, 2747⟩, ⟨(some 3), 7330, 5, true, 2143⟩, ⟨(some 4), 7281, 13, false, 2361⟩, ⟨(some 5), 3465, 10, false, 2361⟩, ⟨(some 6), 20739, 2, true, 2143⟩], 0x80000401102008000000002004000000000800080000000000045000⟩,
    0⟩,
  ⟨⟨7882, 0, []⟩,
    ⟨7882, rawLanesWithFallback 7882 0 #v[(decodePositions 6 0x40fd066d00b5ba16514292d044b0), 0, ((Nat.shiftLeft 1 3121) ||| (Nat.shiftLeft 1 29919)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34138)), 0, ((Nat.shiftLeft 1 29919)), 0, 0, 0, ((Nat.shiftLeft 1 25361)), 0, 0, 0, ((Nat.shiftLeft 1 17584) ||| (Nat.shiftLeft 1 33274)), ((Nat.shiftLeft 1 4483) ||| (Nat.shiftLeft 1 11599) ||| (Nat.shiftLeft 1 33539)), 0, 0], [⟨(some 0), 9662, 11, true, 9286⟩, ⟨(some 1), 12919, 12, false, 7397⟩, ⟨(some 2), 7425, 8, false, 6273⟩, ⟨(some 3), 7210, 1, true, 157⟩, ⟨(some 6), 20836, 2, true, 2118⟩, ⟨(some 7), 28756, 8, true, 2840⟩, ⟨(some 8), 37766, 13, false, 17731⟩, ⟨(some 9), 6463, 3, false, 5255⟩], 0x2011100000000020000000000004000200000000000000000000001800618⟩,
    0⟩,
  ⟨⟨7888, 0, []⟩,
    ⟨7888, rawLanesWithFallback 7888 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28217)), ((Nat.shiftLeft 1 28217)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28217)), 0, 0, ((Nat.shiftLeft 1 28217)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 12934, 4, false, 7160⟩, ⟨(some 3), 7216, 1, true, 184⟩, ⟨(some 6), 20849, 11, false, 3569⟩], 0x1000000002000000000000800080000000000000000000⟩,
    0⟩,
  ⟨⟨7907, 0, []⟩,
    ⟨7907, rawLanesWithFallback 7907 0 #v[0, ((Nat.shiftLeft 1 40148)), (decodePositions 4 0x11e48132940fd70065a), ((Nat.shiftLeft 1 17039) ||| (Nat.shiftLeft 1 18220) ||| (Nat.shiftLeft 1 32613)), (decodePositions 5 0x9d7e1124611cf823980076e), ((Nat.shiftLeft 1 2641) ||| (Nat.shiftLeft 1 16874) ||| (Nat.shiftLeft 1 17890)), ((Nat.shiftLeft 1 22704)), 0, ((Nat.shiftLeft 1 1947) ||| (Nat.shiftLeft 1 22677)), ((Nat.shiftLeft 1 1902) ||| (Nat.shiftLeft 1 18238)), ((Nat.shiftLeft 1 17033) ||| (Nat.shiftLeft 1 17081)), ((Nat.shiftLeft 1 19772) ||| (Nat.shiftLeft 1 31864)), (decodePositions 4 0x13afc11cf822048076e), (decodePositions 4 0xb10c1178820f500a51), ((Nat.shiftLeft 1 17081) ||| (Nat.shiftLeft 1 19813) ||| (Nat.shiftLeft 1 36210)), ((Nat.shiftLeft 1 31864)), 0, (decodePositions 4 0x10b46162c0254e8117f), (decodePositions 5 0x9cd411e481329403b70065a), ((Nat.shiftLeft 1 18220) ||| (Nat.shiftLeft 1 18622)), 0, ((Nat.shiftLeft 1 18981)), (decodePositions 5 0x90010cc5e1625406cf006df), (decodePositions 4 0xd53e11cf823980076e)], [⟨(some 0), 9639, 0, false, 9639⟩, ⟨(some 1), 12875, 8, false, 7911⟩, ⟨(some 2), 7400, 9, true, 2361⟩, ⟨(some 3), 7304, 7, false, 1303⟩, ⟨(some 6), 20861, 2, false, 1303⟩, ⟨(some 8), 37705, 3, true, 2587⟩, ⟨(some 9), 6390, 5, true, 2587⟩], 0x400a020000040182203000801802402028018010041000100208202c0182004000⟩,
    0⟩,
  ⟨⟨7911, 0, []⟩,
    ⟨7911, rawLanesWithFallback 7911 0 #v[((Nat.shiftLeft 1 3371)), 0, ((Nat.shiftLeft 1 5132)), (decodePositions 6 0x41a18725f0c7c810d7c185b8307c), ((Nat.shiftLeft 1 22978)), (decodePositions 9 0x9329123d61c7ac2cbc8433504f380478808bc00ada), 0, 0, 0, ((Nat.shiftLeft 1 3007) ||| (Nat.shiftLeft 1 11303)), ((Nat.shiftLeft 1 36133)), 0, ((Nat.shiftLeft 1 10281) ||| (Nat.shiftLeft 1 39719)), (decodePositions 8 0xe3d61c46c343a8644e0a4fa10cd408bc00ada), 0, 0, ((Nat.shiftLeft 1 37415)), ((Nat.shiftLeft 1 35348)), 0, (decodePositions 4 0x12cde1913831f2041db), (decodePositions 17 0x9b4413114252f042300761a0df4618f90293e84f8709924125402236841970573e06d0008c800a51), ((Nat.shiftLeft 1 35348)), 0, ((Nat.shiftLeft 1 11303) ||| (Nat.shiftLeft 1 39719))], [⟨(some 0), 9635, 8, false, 7907⟩, ⟨(some 1), 12879, 4, false, 11733⟩, ⟨(some 2), 7414, 13, false, 7397⟩, ⟨(some 3), 7318, 14, false, 471⟩, ⟨(some 4), 7695, 15, false, 2121⟩, ⟨(some 5), 3591, 10, false, 2121⟩, ⟨(some 7), 28789, 11, false, 7397⟩, ⟨(some 8), 37721, 1, false, 6405⟩, ⟨(some 9), 6405, 0, false, 6405⟩], 0x60000008672c4000008200000001036000000800c0000000010340089500000002⟩,
    0⟩,
  ⟨⟨7913, 0, []⟩,
    ⟨7913, rawLanesWithFallback 7913 0 #v[((Nat.shiftLeft 1 22500)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22500)), 0, ((Nat.shiftLeft 1 22500)), 0, 0, 0, ((Nat.shiftLeft 1 22500)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22500)), 0, 0, ((Nat.shiftLeft 1 22500)), 0], [⟨(some 2), 7412, 0, false, 7412⟩, ⟨(some 7), 28792, 1, false, 7408⟩], 0x20000000100000000000002000000000400001000000000000000000000008⟩,
    0⟩,
  ⟨⟨8143, 0, []⟩,
    ⟨8143, rawLanesWithFallback 8143 0 #v[0, ((Nat.shiftLeft 1 20499)), 0, 0, ((Nat.shiftLeft 1 10606)), 0, ((Nat.shiftLeft 1 20499)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10606)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16300) ||| (Nat.shiftLeft 1 24076)), 0, 0, 0, ((Nat.shiftLeft 1 24076)), 0, 0], [⟨(some 0), 8800, 4, false, 8152⟩, ⟨(some 2), 7926, 9, false, 217⟩, ⟨(some 5), 217, 0, false, 217⟩, ⟨(some 9), 8152, 0, false, 8152⟩], 0x40000000002400000000000400000000000000000080040000000001000⟩,
    0⟩,
  ⟨⟨8152, 0, []⟩,
    ⟨8152, rawLanesWithFallback 8152 0 #v[0, (decodePositions 5 0x917d0fd4216958242503211), ((Nat.shiftLeft 1 14047) ||| (Nat.shiftLeft 1 37245) ||| (Nat.shiftLeft 1 38562)), 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 8 0x12d44245f44465075920c5721717c28a781088), 0, 0, (decodePositions 6 0x4b510917d0ab820d31407c800472), 0, 0, 0, 0, 0, (decodePositions 4 0xd6a6186001b6f80a38), 0, (decodePositions 7 0x207583aff875920b8be13690051680750)], [⟨(some 0), 8791, 0, false, 8791⟩, ⟨(some 1), 13068, 2, false, 5176⟩, ⟨(some 4), 8613, 2, false, 6405⟩, ⟨(some 7), 27593, 15, false, 6405⟩, ⟨(some 8), 37092, 1, false, 13708⟩, ⟨(some 9), 8143, 0, false, 8143⟩], 0xc0c0039000000000000000c0c00000602000000000000000000000000081901000⟩,
    0⟩,
  ⟨⟨8156, 0, []⟩,
    ⟨8156, rawLanesWithFallback 8156 0 #v[0, 0, ((Nat.shiftLeft 1 20575) ||| (Nat.shiftLeft 1 21395) ||| (Nat.shiftLeft 1 36582)), 0, ((Nat.shiftLeft 1 6937) ||| (Nat.shiftLeft 1 17025) ||| (Nat.shiftLeft 1 22805)), (decodePositions 18 0x4e76097a812b3e2549048a885e1c0baa8163602c4c847e007fb00febc1118815b10174a02d7c0106001d8), (decodePositions 5 0x5d1f0b45014e4c160480efc), (decodePositions 8 0x12f9e245442f65855c908fc010ad4176901cd8), (decodePositions 24 0x12f502549048a888e720f748178702eaa053960a724127ec23f0046f407fb00febc1acd03597068680cc2c18008188602b6201cc40269801d8), ((Nat.shiftLeft 1 6937) ||| (Nat.shiftLeft 1 17025)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21268) ||| (Nat.shiftLeft 1 23839)), (decodePositions 8 0x12efa257f84aa887ba40a724127ec195e03001), ((Nat.shiftLeft 1 6937) ||| (Nat.shiftLeft 1 23080) ||| (Nat.shiftLeft 1 23839)), (decodePositions 4 0xa6380cc0c196602c71), 0, 0, 0, 0, 0], [⟨(some 0), 8784, 6, true, 2996⟩, ⟨(some 1), 13065, 6, true, 7408⟩, ⟨(some 8), 37089, 1, false, 13727⟩, ⟨(some 9), 8136, 5, false, 2239⟩], 0x18022060080000000000000003606c0c01b0300600001800000⟩,
    0⟩,
  ⟨⟨8204, 0, []⟩,
    ⟨8204, rawLanesWithFallback 8204 0 #v[0, (decodePositions 8 0x12f4e1ec18342684ef606f4e0d68016eb80b8e), 0, 0, 0, 0, ((Nat.shiftLeft 1 37379)), ((Nat.shiftLeft 1 31510) ||| (Nat.shiftLeft 1 31868)), 0, ((Nat.shiftLeft 1 6409) ||| (Nat.shiftLeft 1 12843)), 0, 0, (decodePositions 7 0x203883e2f85d280a52c0ef2c0c2f808e2), 0, 0, 0, ((Nat.shiftLeft 1 32228)), 0, ((Nat.shiftLeft 1 6639) ||| (Nat.shiftLeft 1 16559)), 0, (decodePositions 4 0xddf8179601f4e035a4), ((Nat.shiftLeft 1 31494)), 0, 0], [⟨(some 0), 9336, 8, false, 343⟩, ⟨(some 1), 13268, 12, true, 6814⟩, ⟨(some 2), 8249, 2, false, 7169⟩, ⟨(some 3), 8261, 2, false, 5996⟩, ⟨(some 4), 8174, 15, false, 165⟩, ⟨(some 5), 429, 11, false, 165⟩, ⟨(some 7), 27789, 1, false, 7169⟩, ⟨(some 8), 36987, 13, true, 6814⟩, ⟨(some 9), 7962, 14, false, 343⟩], 0x8108000028000080000000022e000001020002080400000000000321000⟩,
    0⟩,
  ⟨⟨8254, 0, []⟩,
    ⟨8254, rawLanesWithFallback 8254 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 963)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 8164, 14, true, 757⟩], 0x8000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨8479, 0, []⟩,
    ⟨8479, rawLanesWithFallback 8479 0 #v[0, 0, 0, ((Nat.shiftLeft 1 3889) ||| (Nat.shiftLeft 1 20841)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11321)), ((Nat.shiftLeft 1 23701)), 0, 0, ((Nat.shiftLeft 1 27677)), 0, 0, 0, ((Nat.shiftLeft 1 22619)), 0, 0, 0, ((Nat.shiftLeft 1 22619)), 0, ((Nat.shiftLeft 1 11321))], [⟨(some 1), 13495, 12, true, 6987⟩, ⟨(some 8), 37294, 8, true, 6987⟩, ⟨(some 9), 8317, 9, true, 6987⟩], 0x400000020000000000200000000200000001001000000000000000080800000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_37_checked : apcqiReplayRows9_37.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_37_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_37 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_37_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
