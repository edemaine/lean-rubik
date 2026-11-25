module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_27 : List RawMixedReplayRow := [
  ⟨⟨5889, 0, []⟩,
    ⟨5889, rawLanesWithFallback 5889 0 #v[0, 0, ((Nat.shiftLeft 1 30511) ||| (Nat.shiftLeft 1 31653)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4695)), 0, (decodePositions 4 0x9ac20dedc10f380929), 0, 0, ((Nat.shiftLeft 1 4695)), ((Nat.shiftLeft 1 4695) ||| (Nat.shiftLeft 1 4735)), 0, 0, ((Nat.shiftLeft 1 4695) ||| (Nat.shiftLeft 1 36918)), 0, 0], [⟨(some 0), 5892, 3, true, 1449⟩, ⟨(some 1), 10089, 1, true, 1449⟩], 0x30000000100200000000800004000000000000000000000000000800000⟩,
    0⟩,
  ⟨⟨5897, 0, []⟩,
    ⟨5897, rawLanesWithFallback 5897 0 #v[0, 0, ((Nat.shiftLeft 1 19884) ||| (Nat.shiftLeft 1 34920)), ((Nat.shiftLeft 1 24158)), 0, ((Nat.shiftLeft 1 38036)), 0, (decodePositions 5 0x94940c6e6140ec17ff80b4b), ((Nat.shiftLeft 1 38036)), ((Nat.shiftLeft 1 17812) ||| (Nat.shiftLeft 1 38007)), 0, ((Nat.shiftLeft 1 29587)), ((Nat.shiftLeft 1 37965)), 0, 0, ((Nat.shiftLeft 1 37486)), 0, ((Nat.shiftLeft 1 34920)), ((Nat.shiftLeft 1 17812) ||| (Nat.shiftLeft 1 39225)), 0, ((Nat.shiftLeft 1 38036)), ((Nat.shiftLeft 1 37965)), ((Nat.shiftLeft 1 19698)), 0], [⟨(some 0), 5886, 5, false, 129⟩, ⟨(some 1), 10097, 11, false, 1457⟩, ⟨(some 3), 9956, 11, true, 6164⟩, ⟨(some 4), 7100, 11, true, 5828⟩, ⟨(some 6), 21064, 4, true, 5829⟩, ⟨(some 8), 36469, 2, true, 9286⟩, ⟨(some 9), 7397, 0, false, 7397⟩], 0x20010200000802000004000000020000400100200c0c0010000002100000000⟩,
    0⟩,
  ⟨⟨5903, 0, []⟩,
    ⟨5903, rawLanesWithFallback 5903 0 #v[0, 0, ((Nat.shiftLeft 1 28567)), (decodePositions 6 0x2c6d855d30a81012a6821d8833af), (decodePositions 8 0x122ae233ac41838792e0df2e13ca41b9883003), 0, ((Nat.shiftLeft 1 26834)), ((Nat.shiftLeft 1 5487)), 0, 0, 0, 0, ((Nat.shiftLeft 1 20265) ||| (Nat.shiftLeft 1 31022) ||| (Nat.shiftLeft 1 37207)), (decodePositions 6 0x3e2e87b440d288157c0254d03254), (decodePositions 4 0xef3c147c824fc00a07), ((Nat.shiftLeft 1 19614) ||| (Nat.shiftLeft 1 37207)), 0, ((Nat.shiftLeft 1 17195) ||| (Nat.shiftLeft 1 36639)), ((Nat.shiftLeft 1 14060) ||| (Nat.shiftLeft 1 33543)), 0, ((Nat.shiftLeft 1 5487)), (decodePositions 6 0x48ab88f1f11b6e10cac1b8b83013), 0, ((Nat.shiftLeft 1 19614))], [⟨(some 0), 5884, 5, false, 1449⟩, ⟨(some 1), 10103, 1, false, 1449⟩, ⟨(some 2), 8726, 9, false, 883⟩, ⟨(some 3), 9950, 8, true, 6310⟩, ⟨(some 4), 7094, 8, true, 5854⟩, ⟨(some 5), 883, 0, false, 883⟩, ⟨(some 7), 26059, 1, true, 5854⟩, ⟨(some 8), 36463, 3, false, 7412⟩, ⟨(some 9), 7412, 0, false, 7412⟩], 0x40001041000000311000044013b9020a000000000000100400023a81c08000000⟩,
    0⟩,
  ⟨⟨5915, 0, []⟩,
    ⟨5915, rawLanesWithFallback 5915 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 4857)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21476)), 0, 0, 0, ((Nat.shiftLeft 1 4857)), ((Nat.shiftLeft 1 33008)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10115, 11, false, 1815⟩, ⟨(some 4), 7112, 8, false, 6082⟩, ⟨(some 5), 899, 0, false, 899⟩], 0x408000000000040000000000000000004000000000000⟩,
    0⟩,
  ⟨⟨5919, 0, []⟩,
    ⟨5919, rawLanesWithFallback 5919 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20839)), 0, 0, 0], [⟨(some 1), 10119, 2, false, 1144⟩], 0x40000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5921, 0, []⟩,
    ⟨5921, rawLanesWithFallback 5921 0 #v[0, 0, ((Nat.shiftLeft 1 653)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36434)), 0, 0, 0, ((Nat.shiftLeft 1 24587)), 0, 0, 0, ((Nat.shiftLeft 1 29683)), ((Nat.shiftLeft 1 24847) ||| (Nat.shiftLeft 1 28530)), 0, ((Nat.shiftLeft 1 36755)), 0, 0, 0, 0, 0], [⟨(some 0), 5982, 5, true, 3023⟩, ⟨(some 2), 8687, 13, false, 3767⟩, ⟨(some 3), 9866, 11, true, 9042⟩, ⟨(some 4), 7124, 0, false, 7124⟩, ⟨(some 7), 26104, 1, true, 6040⟩, ⟨(some 9), 7325, 13, false, 5254⟩], 0x200012002000000000004000000000100000000000100000000⟩,
    0⟩,
  ⟨⟨5924, 0, []⟩,
    ⟨5924, rawLanesWithFallback 5924 0 #v[0, (decodePositions 4 0xcdf2163bc2065805a7), 0, 0, ((Nat.shiftLeft 1 21347)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21347) ||| (Nat.shiftLeft 1 22073)), ((Nat.shiftLeft 1 19207) ||| (Nat.shiftLeft 1 34353)), 0, 0, ((Nat.shiftLeft 1 16587)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22395))], [⟨(some 0), 5976, 8, false, 33⟩, ⟨(some 1), 10124, 11, false, 1820⟩, ⟨(some 2), 8669, 13, false, 3766⟩, ⟨(some 3), 9878, 14, true, 6164⟩, ⟨(some 8), 36392, 3, false, 17731⟩, ⟨(some 9), 7343, 13, false, 5255⟩], 0x400000000000000000000000400000006820000000000000000000800000003000⟩,
    0⟩,
  ⟨⟨5939, 0, []⟩,
    ⟨5939, rawLanesWithFallback 5939 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24489)), 0, ((Nat.shiftLeft 1 24546)), ((Nat.shiftLeft 1 20743)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24489)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10139, 2, true, 1144⟩, ⟨(some 4), 7136, 0, false, 7136⟩], 0x400000000000000010100000080000000000000000000⟩,
    0⟩,
  ⟨⟨5951, 0, []⟩,
    ⟨5951, rawLanesWithFallback 5951 0 #v[0, ((Nat.shiftLeft 1 21278)), ((Nat.shiftLeft 1 26352)), ((Nat.shiftLeft 1 14262)), ((Nat.shiftLeft 1 7965) ||| (Nat.shiftLeft 1 18398) ||| (Nat.shiftLeft 1 30462)), ((Nat.shiftLeft 1 19271) ||| (Nat.shiftLeft 1 21239)), 0, 0, ((Nat.shiftLeft 1 19271) ||| (Nat.shiftLeft 1 21239)), ((Nat.shiftLeft 1 18952) ||| (Nat.shiftLeft 1 31552)), 0, ((Nat.shiftLeft 1 21232) ||| (Nat.shiftLeft 1 21278) ||| (Nat.shiftLeft 1 26352)), ((Nat.shiftLeft 1 4313)), ((Nat.shiftLeft 1 4356)), ((Nat.shiftLeft 1 14262) ||| (Nat.shiftLeft 1 22005)), ((Nat.shiftLeft 1 4313)), 0, ((Nat.shiftLeft 1 18936) ||| (Nat.shiftLeft 1 22701)), ((Nat.shiftLeft 1 21221)), ((Nat.shiftLeft 1 36647)), 0, 0, ((Nat.shiftLeft 1 14673)), 0], [⟨(some 0), 5956, 4, true, 1384⟩, ⟨(some 1), 10151, 2, true, 1384⟩, ⟨(some 8), 36367, 1, true, 1375⟩, ⟨(some 9), 7386, 5, true, 1375⟩], 0x100000000400b0000040180001200004001000060000000360440000801000⟩,
    0⟩,
  ⟨⟨5961, 0, []⟩,
    ⟨5961, rawLanesWithFallback 5961 0 #v[0, (decodePositions 11 0x23cac473587ba60f55c1e8ac33eb067d50ceb414e6c29c58531d), (decodePositions 8 0x138a41f9c03c6d058d00af06144e4281f02c08), 0, ((Nat.shiftLeft 1 13002) ||| (Nat.shiftLeft 1 31678)), ((Nat.shiftLeft 1 11123)), (decodePositions 11 0x246dc479588e6b0f74c1eab839c7867d60ceb414e2c298e8503e), 0, 0, 0, ((Nat.shiftLeft 1 36591)), (decodePositions 4 0xf76a19f5829c58531d), ((Nat.shiftLeft 1 30947)), 0, ((Nat.shiftLeft 1 4738) ||| (Nat.shiftLeft 1 21995)), (decodePositions 7 0x239d8473587ba60f45619f5829c58531d), 0, (decodePositions 4 0x11bf419d682a0185395), (decodePositions 8 0x138a41f9c03c6d057830a73614ce01965004df), ((Nat.shiftLeft 1 4386)), 0, (decodePositions 8 0x139c0237e833ea8675a0af061500c29ca83682), ((Nat.shiftLeft 1 11123) ||| (Nat.shiftLeft 1 35864)), 0], [⟨(some 0), 5940, 6, false, 1384⟩, ⟨(some 1), 10161, 2, false, 1384⟩, ⟨(some 2), 8745, 7, false, 2747⟩, ⟨(some 3), 9850, 15, true, 1303⟩, ⟨(some 6), 21073, 12, true, 1303⟩, ⟨(some 7), 26115, 4, false, 2747⟩, ⟨(some 8), 36449, 9, false, 19361⟩, ⟨(some 9), 7353, 8, false, 5961⟩], 0x18004800002107008000c0020800004804040000000002420001200067040000⟩,
    0⟩,
  ⟨⟨5967, 0, []⟩,
    ⟨5967, rawLanesWithFallback 5967 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20581)), 0, 0, 0, 0], [⟨(some 7), 26125, 5, false, 6442⟩], 0x2000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5996, 0, []⟩,
    ⟨5996, rawLanesWithFallback 5996 0 #v[(decodePositions 6 0x449e084a10b34e1636c2a03851bf), 0, ((Nat.shiftLeft 1 21338)), 0, ((Nat.shiftLeft 1 21338)), 0, ((Nat.shiftLeft 1 20501) ||| (Nat.shiftLeft 1 32138)), (decodePositions 5 0x77090b34e1535c295b84b44), 0, ((Nat.shiftLeft 1 34450)), 0, ((Nat.shiftLeft 1 21338)), ((Nat.shiftLeft 1 15919) ||| (Nat.shiftLeft 1 32138)), 0, 0, ((Nat.shiftLeft 1 20185) ||| (Nat.shiftLeft 1 21338)), 0, ((Nat.shiftLeft 1 21338)), ((Nat.shiftLeft 1 750) ||| (Nat.shiftLeft 1 24248)), 0, 0, 0, 0, (decodePositions 10 0x453b078db0ae8e153e41c2c0316705dce0b72413bf00fdf)], [⟨(some 0), 5904, 9, true, 33⟩, ⟨(some 1), 10196, 11, true, 1820⟩, ⟨(some 2), 8657, 13, false, 165⟩, ⟨(some 3), 9932, 1, false, 8204⟩, ⟨(some 4), 7169, 0, false, 7169⟩, ⟨(some 5), 939, 10, true, 299⟩, ⟨(some 6), 21104, 8, false, 6051⟩, ⟨(some 7), 26157, 1, true, 6405⟩, ⟨(some 8), 36428, 4, false, 9286⟩, ⟨(some 9), 7430, 1, true, 7397⟩], 0x6640000000000002004000050000005000400000800008c2800001000010000044⟩,
    0⟩
]

private theorem apcqiReplayRows9_27_checked : apcqiReplayRows9_27.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_27_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_27 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_27_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
