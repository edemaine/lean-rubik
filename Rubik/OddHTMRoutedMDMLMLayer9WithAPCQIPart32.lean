module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_32 : List RawMixedReplayRow := [
  ⟨⟨6442, 0, []⟩,
    ⟨6442, rawLanesWithFallback 6442 0 #v[((Nat.shiftLeft 1 33971)), 0, 0, ((Nat.shiftLeft 1 33263)), 0, 0, 0, ((Nat.shiftLeft 1 33971)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 8865, 3, true, 6273⟩, ⟨(some 4), 7041, 5, false, 5967⟩], 0x400000000001000000008⟩,
    0⟩,
  ⟨⟨6446, 0, []⟩,
    ⟨6446, rawLanesWithFallback 6446 0 #v[((Nat.shiftLeft 1 25961)), (decodePositions 4 0xda181694829058280d), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25481)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21010) ||| (Nat.shiftLeft 1 26765)), 0, 0, ((Nat.shiftLeft 1 23122) ||| (Nat.shiftLeft 1 27916)), 0, ((Nat.shiftLeft 1 33146)), 0, 0, ((Nat.shiftLeft 1 27916))], [⟨(some 0), 6058, 14, false, 1197⟩, ⟨(some 1), 10775, 11, false, 2121⟩, ⟨(some 2), 8879, 8, true, 6239⟩, ⟨(some 4), 7055, 3, false, 6183⟩, ⟨(some 8), 36078, 3, false, 5490⟩], 0x400000000020008080000040800000000000000000000080000000000000115004⟩,
    0⟩,
  ⟨⟨6448, 0, []⟩,
    ⟨6448, rawLanesWithFallback 6448 0 #v[0, ((Nat.shiftLeft 1 24065)), 0, 0, ((Nat.shiftLeft 1 3011) ||| (Nat.shiftLeft 1 11943) ||| (Nat.shiftLeft 1 28091)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23946)), ((Nat.shiftLeft 1 1095) ||| (Nat.shiftLeft 1 3011) ||| (Nat.shiftLeft 1 11003)), 0, ((Nat.shiftLeft 1 22515)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6055, 9, true, 5337⟩, ⟨(some 1), 10773, 2, false, 1431⟩, ⟨(some 2), 8877, 15, false, 6929⟩, ⟨(some 8), 36083, 3, true, 6932⟩, ⟨(some 9), 7827, 11, true, 6229⟩], 0x2000600008000000000000000040000000001000⟩,
    0⟩,
  ⟨⟨6611, 0, []⟩,
    ⟨6611, rawLanesWithFallback 6611 0 #v[0, 0, 0, ((Nat.shiftLeft 1 23317)), 0, ((Nat.shiftLeft 1 30554)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23303) ||| (Nat.shiftLeft 1 29663)), ((Nat.shiftLeft 1 38160)), 0, 0, (decodePositions 5 0x76490cb2c13c741d9f80f15), 0, ((Nat.shiftLeft 1 23317)), 0, (decodePositions 6 0x32cb0644809e3a08c10078a80870), ((Nat.shiftLeft 1 34736)), 0], [⟨(some 0), 6615, 0, false, 6615⟩, ⟨(some 2), 5840, 6, true, 1312⟩, ⟨(some 3), 9224, 6, false, 5441⟩, ⟨(some 4), 9968, 15, true, 1312⟩, ⟨(some 6), 22013, 4, false, 5441⟩, ⟨(some 8), 38875, 2, true, 5441⟩, ⟨(some 9), 6994, 7, true, 5441⟩], 0x23000000200020100000004210000000000000000000001000010000000000⟩,
    0⟩,
  ⟨⟨6615, 0, []⟩,
    ⟨6615, rawLanesWithFallback 6615 0 #v[0, ((Nat.shiftLeft 1 3931) ||| (Nat.shiftLeft 1 33420) ||| (Nat.shiftLeft 1 34137)), 0, ((Nat.shiftLeft 1 28072) ||| (Nat.shiftLeft 1 29423)), 0, ((Nat.shiftLeft 1 15810) ||| (Nat.shiftLeft 1 37159)), ((Nat.shiftLeft 1 23180) ||| (Nat.shiftLeft 1 34137)), 0, ((Nat.shiftLeft 1 39584)), 0, ((Nat.shiftLeft 1 7686) ||| (Nat.shiftLeft 1 28072)), 0, ((Nat.shiftLeft 1 39259)), ((Nat.shiftLeft 1 21579)), ((Nat.shiftLeft 1 23303) ||| (Nat.shiftLeft 1 36403)), ((Nat.shiftLeft 1 22930) ||| (Nat.shiftLeft 1 33420) ||| (Nat.shiftLeft 1 34137)), 0, ((Nat.shiftLeft 1 34137)), 0, ((Nat.shiftLeft 1 23100)), ((Nat.shiftLeft 1 729)), ((Nat.shiftLeft 1 3931) ||| (Nat.shiftLeft 1 33420)), ((Nat.shiftLeft 1 8360) ||| (Nat.shiftLeft 1 37075)), 0], [⟨(some 0), 6611, 0, false, 6611⟩, ⟨(some 1), 10935, 3, false, 6611⟩, ⟨(some 2), 5854, 0, false, 5854⟩, ⟨(some 4), 9982, 14, true, 1291⟩, ⟨(some 5), 1717, 10, true, 1291⟩, ⟨(some 7), 26773, 1, false, 5854⟩, ⟨(some 8), 38870, 1, false, 6987⟩, ⟨(some 9), 6987, 0, false, 6987⟩], 0x810042000080002000085002a00008001400000040001080200001000014000⟩,
    0⟩,
  ⟨⟨6620, 0, []⟩,
    ⟨6620, rawLanesWithFallback 6620 0 #v[0, 0, ((Nat.shiftLeft 1 12311) ||| (Nat.shiftLeft 1 36983)), ((Nat.shiftLeft 1 14247)), ((Nat.shiftLeft 1 36983)), 0, 0, ((Nat.shiftLeft 1 5632) ||| (Nat.shiftLeft 1 8305) ||| (Nat.shiftLeft 1 22705)), ((Nat.shiftLeft 1 14247) ||| (Nat.shiftLeft 1 31045)), 0, 0, 0, ((Nat.shiftLeft 1 17345)), ((Nat.shiftLeft 1 34143)), 0, ((Nat.shiftLeft 1 12289) ||| (Nat.shiftLeft 1 20086)), ((Nat.shiftLeft 1 11910) ||| (Nat.shiftLeft 1 11921) ||| (Nat.shiftLeft 1 31404)), 0, 0, ((Nat.shiftLeft 1 14247)), ((Nat.shiftLeft 1 11910) ||| (Nat.shiftLeft 1 23334)), 0, 0, ((Nat.shiftLeft 1 11824) ||| (Nat.shiftLeft 1 12289) ||| (Nat.shiftLeft 1 36983))], [⟨(some 0), 6600, 8, false, 11⟩, ⟨(some 1), 10940, 11, false, 6620⟩, ⟨(some 2), 5849, 0, false, 5849⟩, ⟨(some 3), 9233, 6, true, 6117⟩, ⟨(some 4), 9977, 15, true, 1259⟩, ⟨(some 6), 22029, 4, true, 6117⟩, ⟨(some 8), 38865, 1, false, 7007⟩, ⟨(some 9), 7007, 0, false, 7007⟩], 0x4180000000202000000412420000100200000000000802000000200020a0000000⟩,
    0⟩,
  ⟨⟨6641, 0, []⟩,
    ⟨6641, rawLanesWithFallback 6641 0 #v[0, ((Nat.shiftLeft 1 24334)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9146, 9, false, 1109⟩], 0x8000⟩,
    0⟩,
  ⟨⟨6773, 0, []⟩,
    ⟨6773, rawLanesWithFallback 6773 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19731)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 11093, 11, false, 6781⟩], 0x200000000000000⟩,
    0⟩,
  ⟨⟨6781, 0, []⟩,
    ⟨6781, rawLanesWithFallback 6781 0 #v[0, 0, ((Nat.shiftLeft 1 22993) ||| (Nat.shiftLeft 1 39145)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39717)), ((Nat.shiftLeft 1 38858)), ((Nat.shiftLeft 1 3489)), 0, 0, ((Nat.shiftLeft 1 22993)), 0, 0], [⟨(some 3), 8936, 6, false, 1353⟩, ⟨(some 4), 9652, 14, true, 815⟩, ⟨(some 8), 38417, 15, false, 2373⟩], 0x1000000000401002000000000000000000000000000000000000080000000⟩,
    0⟩,
  ⟨⟨6797, 0, []⟩,
    ⟨6797, rawLanesWithFallback 6797 0 #v[0, 0, ((Nat.shiftLeft 1 4469) ||| (Nat.shiftLeft 1 39506)), 0, (decodePositions 4 0x123c4218542cc6847f4), (decodePositions 4 0x11912167c0263e84409), ((Nat.shiftLeft 1 14173) ||| (Nat.shiftLeft 1 23454) ||| (Nat.shiftLeft 1 38430)), 0, ((Nat.shiftLeft 1 29567)), ((Nat.shiftLeft 1 1466)), 0, (decodePositions 4 0x131e816ce42c7c82a52), ((Nat.shiftLeft 1 18881) ||| (Nat.shiftLeft 1 22925)), ((Nat.shiftLeft 1 10468) ||| (Nat.shiftLeft 1 18679)), 0, ((Nat.shiftLeft 1 1466) ||| (Nat.shiftLeft 1 24509) ||| (Nat.shiftLeft 1 34598)), 0, ((Nat.shiftLeft 1 12645)), ((Nat.shiftLeft 1 35068)), 0, 0, (decodePositions 4 0x10e4c1ffc42c1402fe8), 0, (decodePositions 4 0x1125c1cf0c1dcf83557)], [⟨(some 0), 7150, 14, true, 1241⟩, ⟨(some 1), 11117, 11, false, 7141⟩, ⟨(some 2), 6113, 0, false, 6113⟩, ⟨(some 3), 8903, 1, true, 3767⟩, ⟨(some 4), 9626, 11, true, 9066⟩, ⟨(some 5), 1882, 10, false, 1120⟩, ⟨(some 7), 27083, 12, false, 11733⟩, ⟨(some 8), 38472, 12, false, 5490⟩, ⟨(some 9), 6485, 13, false, 862⟩], 0x50001840000000810000001400010028240000800400004431006200081000000⟩,
    0⟩,
  ⟨⟨6814, 0, []⟩,
    ⟨6814, rawLanesWithFallback 6814 0 #v[0, ((Nat.shiftLeft 1 23007) ||| (Nat.shiftLeft 1 27727)), ((Nat.shiftLeft 1 11233)), ((Nat.shiftLeft 1 33601) ||| (Nat.shiftLeft 1 34251)), ((Nat.shiftLeft 1 33551)), 0, ((Nat.shiftLeft 1 15836) ||| (Nat.shiftLeft 1 23007) ||| (Nat.shiftLeft 1 33551)), ((Nat.shiftLeft 1 16848) ||| (Nat.shiftLeft 1 31885) ||| (Nat.shiftLeft 1 35967)), 0, 0, ((Nat.shiftLeft 1 35967)), ((Nat.shiftLeft 1 33551)), 0, 0, ((Nat.shiftLeft 1 17269) ||| (Nat.shiftLeft 1 29216) ||| (Nat.shiftLeft 1 35967)), ((Nat.shiftLeft 1 29279)), ((Nat.shiftLeft 1 13282) ||| (Nat.shiftLeft 1 33601)), ((Nat.shiftLeft 1 15836) ||| (Nat.shiftLeft 1 33551)), ((Nat.shiftLeft 1 11233) ||| (Nat.shiftLeft 1 18145)), ((Nat.shiftLeft 1 15262) ||| (Nat.shiftLeft 1 16954) ||| (Nat.shiftLeft 1 30810)), ((Nat.shiftLeft 1 15085)), ((Nat.shiftLeft 1 11233) ||| (Nat.shiftLeft 1 23007) ||| (Nat.shiftLeft 1 33551)), 0, 0], [⟨(some 2), 6117, 0, false, 6117⟩, ⟨(some 3), 8884, 15, false, 1820⟩, ⟨(some 4), 9639, 0, false, 9639⟩, ⟨(some 5), 1891, 0, false, 1891⟩, ⟨(some 6), 21812, 4, true, 9286⟩, ⟨(some 7), 27090, 11, false, 12866⟩, ⟨(some 8), 38479, 6, false, 7628⟩, ⟨(some 9), 6502, 14, false, 352⟩], 0x24020a200a02403040090000000200100000001104200000808008024000⟩,
    0⟩,
  ⟨⟨6830, 0, []⟩,
    ⟨6830, rawLanesWithFallback 6830 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38681)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 7114, 5, true, 2579⟩], 0x400000000000000000000000000000000000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_32_checked : apcqiReplayRows9_32.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_32_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_32 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_32_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
