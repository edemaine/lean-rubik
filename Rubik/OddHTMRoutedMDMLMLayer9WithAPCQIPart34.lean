module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_34 : List RawMixedReplayRow := [
  ⟨⟨6989, 0, []⟩,
    ⟨6989, rawLanesWithFallback 6989 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23651)), 0], [⟨(some 7), 27179, 7, false, 7173⟩], 0x400000000000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨7007, 0, []⟩,
    ⟨7007, rawLanesWithFallback 7007 0 #v[0, 0, ((Nat.shiftLeft 1 10773) ||| (Nat.shiftLeft 1 23448) ||| (Nat.shiftLeft 1 28640)), 0, ((Nat.shiftLeft 1 28632)), 0, ((Nat.shiftLeft 1 32049) ||| (Nat.shiftLeft 1 34256)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2911) ||| (Nat.shiftLeft 1 23448) ||| (Nat.shiftLeft 1 28640)), 0, 0, 0, (decodePositions 7 0x21f5042e807d310dd701a4042d1884e76), 0, ((Nat.shiftLeft 1 20086)), (decodePositions 5 0x7d310b730168c42b6780b95), 0, 0, ((Nat.shiftLeft 1 1884) ||| (Nat.shiftLeft 1 17616) ||| (Nat.shiftLeft 1 34256)), 0, 0], [⟨(some 0), 6940, 8, false, 2243⟩, ⟨(some 1), 11327, 11, false, 6945⟩, ⟨(some 3), 8786, 9, false, 1375⟩, ⟨(some 9), 6620, 0, false, 6620⟩], 0xb0000010580200082c00000000820000000000000180000200004800000⟩,
    0⟩,
  ⟨⟨7029, 0, []⟩,
    ⟨7029, rawLanesWithFallback 7029 0 #v[0, 0, 0, (decodePositions 5 0x5d3d090e20cf8419cc00d9c), ((Nat.shiftLeft 1 13303)), (decodePositions 5 0x87e710dfe205741f7d00883), ((Nat.shiftLeft 1 33773)), (decodePositions 8 0x107fe17cd42ceb0486f068d80ce60167880de5), 0, 0, ((Nat.shiftLeft 1 18545) ||| (Nat.shiftLeft 1 23745)), 0, 0, 0, 0, 0, (decodePositions 8 0x107fe1d0942e9e845d107df40f1180ff180d9c), ((Nat.shiftLeft 1 33773) ||| (Nat.shiftLeft 1 34444)), 0, 0, ((Nat.shiftLeft 1 18545)), (decodePositions 4 0x1117c0e5d013bd802f5), 0, ((Nat.shiftLeft 1 3402) ||| (Nat.shiftLeft 1 10107) ||| (Nat.shiftLeft 1 34444))], [⟨(some 0), 6913, 4, false, 3389⟩, ⟨(some 1), 11349, 2, true, 5939⟩, ⟨(some 2), 6416, 0, false, 6416⟩, ⟨(some 4), 9420, 7, true, 1820⟩, ⟨(some 5), 1940, 0, true, 1820⟩, ⟨(some 7), 27164, 7, false, 6416⟩, ⟨(some 8), 38648, 1, false, 3389⟩, ⟨(some 9), 6671, 5, true, 5939⟩], 0x14000240040000000422000000000000000018000008904001002008800000000⟩,
    0⟩,
  ⟨⟨7048, 0, []⟩,
    ⟨7048, rawLanesWithFallback 7048 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4259) ||| (Nat.shiftLeft 1 9293)), 0, ((Nat.shiftLeft 1 4259)), 0, 0, ((Nat.shiftLeft 1 6445)), 0, 0, ((Nat.shiftLeft 1 4259) ||| (Nat.shiftLeft 1 9293)), 0, 0, ((Nat.shiftLeft 1 1265) ||| (Nat.shiftLeft 1 4259) ||| (Nat.shiftLeft 1 23123)), 0, 0, ((Nat.shiftLeft 1 4259) ||| (Nat.shiftLeft 1 9293)), 0, 0, ((Nat.shiftLeft 1 4259)), 0], [⟨(some 4), 9381, 13, false, 185⟩, ⟨(some 5), 1997, 10, false, 185⟩], 0x100000000400000006000000010000000100000000400001000000000000000⟩,
    0⟩,
  ⟨⟨7049, 0, []⟩,
    ⟨7049, rawLanesWithFallback 7049 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 24272)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24272)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 22163, 7, false, 5997⟩], 0x100000000000000000008000000000000⟩,
    0⟩,
  ⟨⟨7064, 0, []⟩,
    ⟨7064, rawLanesWithFallback 7064 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23626)), 0, 0, ((Nat.shiftLeft 1 23626)), 0, ((Nat.shiftLeft 1 23626)), 0, 0, ((Nat.shiftLeft 1 23626)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 6368, 1, true, 867⟩, ⟨(some 7), 27218, 4, true, 867⟩], 0x4000000400001000000000400000000000000⟩,
    0⟩,
  ⟨⟨7067, 0, []⟩,
    ⟨7067, rawLanesWithFallback 7067 0 #v[0, ((Nat.shiftLeft 1 29935)), (decodePositions 4 0xf3ee17ff4204680ba3), 0, ((Nat.shiftLeft 1 26575)), 0, (decodePositions 4 0x109361c1f833e784800), 0, 0, ((Nat.shiftLeft 1 30407) ||| (Nat.shiftLeft 1 31223)), 0, ((Nat.shiftLeft 1 22733)), ((Nat.shiftLeft 1 34677)), 0, 0, ((Nat.shiftLeft 1 18332) ||| (Nat.shiftLeft 1 18432)), ((Nat.shiftLeft 1 34462)), (decodePositions 4 0xf3ee134bc1acc80c59), ((Nat.shiftLeft 1 24573) ||| (Nat.shiftLeft 1 29935) ||| (Nat.shiftLeft 1 31223)), 0, 0, ((Nat.shiftLeft 1 26575) ||| (Nat.shiftLeft 1 28798)), 0, ((Nat.shiftLeft 1 34677))], [⟨(some 0), 6879, 0, false, 6879⟩, ⟨(some 2), 6371, 1, true, 927⟩, ⟨(some 3), 8768, 9, false, 2143⟩, ⟨(some 4), 9443, 7, false, 2039⟩, ⟨(some 5), 2039, 0, false, 2039⟩, ⟨(some 6), 22177, 12, false, 2143⟩, ⟨(some 7), 27221, 4, true, 927⟩, ⟨(some 8), 38699, 7, false, 6879⟩, ⟨(some 9), 6705, 8, false, 6323⟩], 0x4000100000001631804088000000002800000c0000001020000400005c010000⟩,
    0⟩,
  ⟨⟨7119, 0, []⟩,
    ⟨7119, rawLanesWithFallback 7119 0 #v[((Nat.shiftLeft 1 23238)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36804) ||| (Nat.shiftLeft 1 40042))], [⟨(some 3), 8667, 7, false, 3389⟩, ⟨(some 6), 22213, 12, false, 1815⟩], 0x100000000000000000000000000000000000000000000000000000000000000010⟩,
    0⟩,
  ⟨⟨7124, 0, []⟩,
    ⟨7124, rawLanesWithFallback 7124 0 #v[0, 0, ((Nat.shiftLeft 1 21005)), 0, ((Nat.shiftLeft 1 21005) ||| (Nat.shiftLeft 1 23233)), ((Nat.shiftLeft 1 2457)), ((Nat.shiftLeft 1 23233)), 0, ((Nat.shiftLeft 1 35189)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21503)), 0, 0, ((Nat.shiftLeft 1 23233)), 0, 0, 0, ((Nat.shiftLeft 1 14173)), 0, 0], [⟨(some 1), 11444, 11, false, 6932⟩, ⟨(some 2), 5921, 0, false, 5921⟩, ⟨(some 3), 8687, 13, false, 3767⟩, ⟨(some 4), 9866, 11, true, 9042⟩, ⟨(some 5), 2108, 10, false, 1358⟩, ⟨(some 6), 22221, 4, true, 6040⟩], 0x200000000000200000004000000000000000200000100402400020000000⟩,
    0⟩,
  ⟨⟨7136, 0, []⟩,
    ⟨7136, rawLanesWithFallback 7136 0 #v[((Nat.shiftLeft 1 21056)), ((Nat.shiftLeft 1 3737)), 0, ((Nat.shiftLeft 1 21056)), ((Nat.shiftLeft 1 12407) ||| (Nat.shiftLeft 1 18483) ||| (Nat.shiftLeft 1 19276)), 0, ((Nat.shiftLeft 1 8436) ||| (Nat.shiftLeft 1 27676)), ((Nat.shiftLeft 1 21056)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8436)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16828) ||| (Nat.shiftLeft 1 21005)), ((Nat.shiftLeft 1 27676)), 0, 0, 0, 0, 0], [⟨(some 1), 11456, 11, false, 6814⟩, ⟨(some 2), 5939, 0, false, 5939⟩, ⟨(some 4), 9909, 6, false, 6183⟩], 0x101200000000000004000000000000100100002001000010008⟩,
    0⟩,
  ⟨⟨7141, 0, []⟩,
    ⟨7141, rawLanesWithFallback 7141 0 #v[0, ((Nat.shiftLeft 1 11167) ||| (Nat.shiftLeft 1 11176)), 0, 0, ((Nat.shiftLeft 1 4707)), ((Nat.shiftLeft 1 12985) ||| (Nat.shiftLeft 1 20419)), ((Nat.shiftLeft 1 21273)), (decodePositions 7 0x239f04695084fe0dcb617aec2ed185cf3), 0, ((Nat.shiftLeft 1 6650)), ((Nat.shiftLeft 1 22491)), ((Nat.shiftLeft 1 11176)), ((Nat.shiftLeft 1 3055)), ((Nat.shiftLeft 1 20426) ||| (Nat.shiftLeft 1 21389) ||| (Nat.shiftLeft 1 37916)), 0, (decodePositions 4 0x12eec15ec815d4019fa), (decodePositions 6 0x4b8286e5b0bd7615ee41d6800cb2), ((Nat.shiftLeft 1 6942) ||| (Nat.shiftLeft 1 11167)), ((Nat.shiftLeft 1 4707) ||| (Nat.shiftLeft 1 6650)), ((Nat.shiftLeft 1 22491)), ((Nat.shiftLeft 1 23674)), ((Nat.shiftLeft 1 21273)), (decodePositions 4 0x13888250702f2d051a9), ((Nat.shiftLeft 1 6650) ||| (Nat.shiftLeft 1 6942) ||| (Nat.shiftLeft 1 35393))], [⟨(some 0), 6800, 6, true, 2039⟩, ⟨(some 1), 11461, 11, false, 6797⟩, ⟨(some 2), 5946, 5, true, 791⟩, ⟨(some 6), 22237, 12, true, 1427⟩, ⟨(some 8), 38537, 1, false, 1245⟩, ⟨(some 9), 7136, 0, false, 7136⟩], 0x409008020020100180360e90c0000300400402002000c0c0100100200000001000⟩,
    0⟩,
  ⟨⟨7147, 0, []⟩,
    ⟨7147, rawLanesWithFallback 7147 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33957)), 0, 0, 0, 0], [⟨(some 4), 9899, 7, false, 7007⟩], 0x400000000000000000000000000000000000000000000000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_34_checked : apcqiReplayRows9_34.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_34_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_34 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_34_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
