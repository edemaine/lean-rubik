module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_14 : List RawMixedReplayRow := [
  ⟨⟨1436, 0, []⟩,
    ⟨1436, rawLanesWithFallback 1436 0 #v[0, ((Nat.shiftLeft 1 773)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 984, 9, false, 38⟩], 0x1000⟩,
    0⟩,
  ⟨⟨1437, 0, []⟩,
    ⟨1437, rawLanesWithFallback 1437 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27153)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15837, 11, false, 933⟩], 0x100000000000000000⟩,
    0⟩,
  ⟨⟨1449, 0, []⟩,
    ⟨1449, rawLanesWithFallback 1449 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20233) ||| (Nat.shiftLeft 1 31576)), 0, 0, ((Nat.shiftLeft 1 13945) ||| (Nat.shiftLeft 1 30928)), 0, 0, ((Nat.shiftLeft 1 13125)), 0, 0, ((Nat.shiftLeft 1 3642) ||| (Nat.shiftLeft 1 26377)), 0, 0, ((Nat.shiftLeft 1 26785)), 0, 0, 0, 0, 0], [⟨(some 1), 16689, 1, false, 5903⟩, ⟨(some 8), 2996, 0, false, 2996⟩, ⟨(some 9), 31929, 5, false, 7408⟩], 0x8000000040000000400000003000000010100000000000000000⟩,
    0⟩,
  ⟨⟨1452, 0, []⟩,
    ⟨1452, rawLanesWithFallback 1452 0 #v[((Nat.shiftLeft 1 2911)), ((Nat.shiftLeft 1 720) ||| (Nat.shiftLeft 1 10656)), ((Nat.shiftLeft 1 1046) ||| (Nat.shiftLeft 1 10656)), ((Nat.shiftLeft 1 7319)), (decodePositions 6 0x14d0027600297003840045480060), ((Nat.shiftLeft 1 4397) ||| (Nat.shiftLeft 1 33001)), (decodePositions 4 0x534009d8006a4005a0), ((Nat.shiftLeft 1 35809)), (decodePositions 5 0x8a180dc8018c542db700c33), (decodePositions 5 0x6e280c8ce08b240e6c808a9), ((Nat.shiftLeft 1 2911) ||| (Nat.shiftLeft 1 3510) ||| (Nat.shiftLeft 1 35809)), ((Nat.shiftLeft 1 18516) ||| (Nat.shiftLeft 1 35296)), ((Nat.shiftLeft 1 3600)), ((Nat.shiftLeft 1 1194) ||| (Nat.shiftLeft 1 2911)), (decodePositions 6 0x4dc008e9211824036d8066900b5f), (decodePositions 6 0x386c06e280c59a0736408f280030), 0, (decodePositions 7 0x25c0045ec089e0105f41be80316481892), 0, ((Nat.shiftLeft 1 3510)), 0, (decodePositions 7 0x22f603bcf862c904b20062480ace014b8), ((Nat.shiftLeft 1 1194)), (decodePositions 9 0x82fa0df401b9f037140211e03f2a073640a5c00b6f)], [⟨(some 2), 1291, 0, false, 1291⟩, ⟨(some 3), 4284, 0, true, 2076⟩, ⟨(some 4), 4555, 10, false, 1291⟩, ⟨(some 5), 21638, 9, false, 1291⟩, ⟨(some 6), 26676, 6, true, 2076⟩, ⟨(some 7), 6542, 6, false, 1291⟩, ⟨(some 8), 2992, 7, false, 1449⟩, ⟨(some 9), 31932, 6, false, 1449⟩], 0x700405c000020000140002401200c020010061545200804209017040002004020⟩,
    0⟩,
  ⟨⟨1457, 0, []⟩,
    ⟨1457, rawLanesWithFallback 1457 0 #v[0, 0, 0, ((Nat.shiftLeft 1 38317)), 0, ((Nat.shiftLeft 1 2181)), ((Nat.shiftLeft 1 37452)), 0, 0, 0, ((Nat.shiftLeft 1 38800)), ((Nat.shiftLeft 1 37452)), 0, 0, 0, ((Nat.shiftLeft 1 2231) ||| (Nat.shiftLeft 1 3603) ||| (Nat.shiftLeft 1 19471)), 0, ((Nat.shiftLeft 1 27693)), 0, 0, 0, ((Nat.shiftLeft 1 2279)), 0, 0], [⟨(some 0), 1446, 7, false, 108⟩, ⟨(some 1), 16697, 11, false, 5897⟩, ⟨(some 3), 4289, 0, true, 1845⟩, ⟨(some 8), 2989, 7, true, 1495⟩, ⟨(some 9), 31937, 4, false, 6040⟩], 0x1000000000000200082000000000401000000000008000100000800000000⟩,
    0⟩,
  ⟨⟨1467, 0, []⟩,
    ⟨1467, rawLanesWithFallback 1467 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3897)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 2924, 0, false, 2924⟩], 0x20000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1475, 0, []⟩,
    ⟨1475, rawLanesWithFallback 1475 0 #v[0, ((Nat.shiftLeft 1 1396)), 0, ((Nat.shiftLeft 1 2612) ||| (Nat.shiftLeft 1 24535)), 0, ((Nat.shiftLeft 1 19969)), ((Nat.shiftLeft 1 29125) ||| (Nat.shiftLeft 1 32756) ||| (Nat.shiftLeft 1 33451)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34824)), 0, ((Nat.shiftLeft 1 8515) ||| (Nat.shiftLeft 1 27436) ||| (Nat.shiftLeft 1 39678)), ((Nat.shiftLeft 1 24564)), 0, 0, ((Nat.shiftLeft 1 34824)), ((Nat.shiftLeft 1 27996)), 0], [⟨(some 0), 1551, 10, false, 1479⟩, ⟨(some 4), 4473, 10, false, 3407⟩, ⟨(some 7), 6485, 13, false, 862⟩, ⟨(some 8), 2905, 0, false, 2905⟩], 0x40001000000009900000040000000000000000000000c010000060000100000⟩,
    0⟩,
  ⟨⟨1476, 0, []⟩,
    ⟨1476, rawLanesWithFallback 1476 0 #v[((Nat.shiftLeft 1 34250)), ((Nat.shiftLeft 1 35779)), 0, 0, ((Nat.shiftLeft 1 20218)), 0, ((Nat.shiftLeft 1 4297)), ((Nat.shiftLeft 1 21519)), 0, ((Nat.shiftLeft 1 2218)), 0, 0, ((Nat.shiftLeft 1 20218)), 0, 0, ((Nat.shiftLeft 1 26455)), 0, ((Nat.shiftLeft 1 3817) ||| (Nat.shiftLeft 1 26455)), ((Nat.shiftLeft 1 4297)), 0, 0, 0, 0, ((Nat.shiftLeft 1 18387))], [⟨(some 0), 1545, 13, true, 1487⟩, ⟨(some 8), 2919, 7, true, 1487⟩, ⟨(some 9), 31956, 6, true, 1487⟩], 0x800000000000000090100000400000400000002000000040080040000000100002⟩,
    0⟩,
  ⟨⟨1479, 0, []⟩,
    ⟨1479, rawLanesWithFallback 1479 0 #v[0, ((Nat.shiftLeft 1 26842)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26842)), 0, 0, ((Nat.shiftLeft 1 26842)), 0, 0, ((Nat.shiftLeft 1 37766)), 0, 0, ((Nat.shiftLeft 1 1106) ||| (Nat.shiftLeft 1 3753)), 0, 0, ((Nat.shiftLeft 1 26842) ||| (Nat.shiftLeft 1 30820) ||| (Nat.shiftLeft 1 38446)), 0, 0, ((Nat.shiftLeft 1 1106) ||| (Nat.shiftLeft 1 23477)), 0, ((Nat.shiftLeft 1 25131) ||| (Nat.shiftLeft 1 38446))], [⟨(some 1), 16719, 11, false, 6179⟩, ⟨(some 3), 4227, 0, true, 3389⟩, ⟨(some 7), 6493, 13, false, 848⟩, ⟨(some 8), 2921, 10, false, 1475⟩, ⟨(some 9), 31959, 4, false, 6323⟩], 0x4080020200000005000000a0000000004000000020000000100000000000002000⟩,
    0⟩,
  ⟨⟨1487, 0, []⟩,
    ⟨1487, rawLanesWithFallback 1487 0 #v[0, 0, (decodePositions 5 0x303104a660888405cd808d3), 0, ((Nat.shiftLeft 1 2259) ||| (Nat.shiftLeft 1 7297)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2259) ||| (Nat.shiftLeft 1 13364)), 0, (decodePositions 4 0x7114094cc089401106), 0, 0, 0, (decodePositions 7 0xc0c41299822a00392a02e6c0469808a7), 0, 0, ((Nat.shiftLeft 1 18442)), 0, 0, ((Nat.shiftLeft 1 2971) ||| (Nat.shiftLeft 1 4358) ||| (Nat.shiftLeft 1 9523)), 0, ((Nat.shiftLeft 1 2259))], [⟨(some 0), 1540, 4, false, 11⟩, ⟨(some 1), 16727, 9, false, 6177⟩, ⟨(some 3), 4244, 10, false, 1375⟩, ⟨(some 8), 2915, 10, false, 2243⟩, ⟨(some 9), 31967, 12, false, 6945⟩], 0x4001030000000100000042c0000000040c002010000000000001200005800000⟩,
    0⟩,
  ⟨⟨1495, 0, []⟩,
    ⟨1495, rawLanesWithFallback 1495 0 #v[((Nat.shiftLeft 1 3677)), 0, (decodePositions 5 0x7960094f80f7d4196b80d6d), 0, ((Nat.shiftLeft 1 4195)), 0, ((Nat.shiftLeft 1 14496)), 0, 0, (decodePositions 4 0x12e6a1371c1ab880ba6), 0, (decodePositions 6 0x30be83a8106ae2037d805d300781), ((Nat.shiftLeft 1 19191)), ((Nat.shiftLeft 1 8619)), ((Nat.shiftLeft 1 3677)), ((Nat.shiftLeft 1 96)), 0, ((Nat.shiftLeft 1 3481) ||| (Nat.shiftLeft 1 31072)), ((Nat.shiftLeft 1 14496) ||| (Nat.shiftLeft 1 18608)), ((Nat.shiftLeft 1 3677)), 0, ((Nat.shiftLeft 1 13681) ||| (Nat.shiftLeft 1 19911)), 0, ((Nat.shiftLeft 1 13064) ||| (Nat.shiftLeft 1 13083) ||| (Nat.shiftLeft 1 31072))], [⟨(some 0), 1528, 0, false, 1528⟩, ⟨(some 1), 16735, 9, false, 5217⟩, ⟨(some 2), 1262, 0, false, 1262⟩, ⟨(some 3), 4263, 0, true, 2747⟩, ⟨(some 4), 4510, 10, false, 2663⟩, ⟨(some 8), 2903, 13, true, 33⟩, ⟨(some 9), 31975, 5, false, 9286⟩], 0x28000030000100900300000404004004c0400003000000020002000000b000010⟩,
    0⟩,
  ⟨⟨1501, 0, []⟩,
    ⟨1501, rawLanesWithFallback 1501 0 #v[0, 0, 0, ((Nat.shiftLeft 1 8521)), 0, 0, 0, ((Nat.shiftLeft 1 4923)), ((Nat.shiftLeft 1 4923)), 0, ((Nat.shiftLeft 1 37468)), 0, 0, 0, ((Nat.shiftLeft 1 4923)), 0, ((Nat.shiftLeft 1 22627)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 1268, 0, false, 1268⟩, ⟨(some 4), 4498, 14, true, 983⟩, ⟨(some 5), 21615, 13, false, 1931⟩], 0x2000008000000000100000400400000000001000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_14_checked : apcqiReplayRows9_14.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_14_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_14 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_14_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
