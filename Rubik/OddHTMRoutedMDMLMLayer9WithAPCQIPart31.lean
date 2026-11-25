module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_31 : List RawMixedReplayRow := [
  ⟨⟨6347, 0, []⟩,
    ⟨6347, rawLanesWithFallback 6347 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33107)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 36564, 12, true, 1837⟩], 0x2000000000000000000000000⟩,
    0⟩,
  ⟨⟨6351, 0, []⟩,
    ⟨6351, rawLanesWithFallback 6351 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24693) ||| (Nat.shiftLeft 1 31108)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26273) ||| (Nat.shiftLeft 1 31108)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1300)), 0, ((Nat.shiftLeft 1 26273)), 0, 0, 0], [⟨(some 3), 9502, 5, false, 1999⟩, ⟨(some 6), 21465, 7, false, 7427⟩, ⟨(some 8), 36575, 8, true, 6281⟩, ⟨(some 9), 7551, 15, false, 7119⟩], 0x800000400000000000000000001800000000000030000000000000000⟩,
    0⟩,
  ⟨⟨6356, 0, []⟩,
    ⟨6356, rawLanesWithFallback 6356 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 4723)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11507)), ((Nat.shiftLeft 1 227) ||| (Nat.shiftLeft 1 21551)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6144, 9, true, 387⟩, ⟨(some 1), 10673, 2, false, 903⟩, ⟨(some 8), 36562, 3, true, 6229⟩, ⟨(some 9), 7556, 11, true, 6932⟩], 0x6400000000000000000040000000000000⟩,
    0⟩,
  ⟨⟨6359, 0, []⟩,
    ⟨6359, rawLanesWithFallback 6359 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4723)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4723)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9494, 1, true, 5189⟩, ⟨(some 7), 26515, 15, false, 6082⟩], 0x10000000000000000000000000000000800000000000000⟩,
    0⟩,
  ⟨⟨6389, 0, []⟩,
    ⟨6389, rawLanesWithFallback 6389 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12653)), 0, 0, 0, 0], [⟨(some 2), 8786, 9, false, 1375⟩], 0x100000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6401, 0, []⟩,
    ⟨6401, rawLanesWithFallback 6401 0 #v[0, ((Nat.shiftLeft 1 8189)), 0, ((Nat.shiftLeft 1 22547)), ((Nat.shiftLeft 1 13034) ||| (Nat.shiftLeft 1 21236)), 0, ((Nat.shiftLeft 1 8189)), 0, 0, ((Nat.shiftLeft 1 8189)), ((Nat.shiftLeft 1 27074)), 0, ((Nat.shiftLeft 1 13034)), 0, 0, 0, ((Nat.shiftLeft 1 30391)), 0, ((Nat.shiftLeft 1 8189) ||| (Nat.shiftLeft 1 26009)), 0, 0, ((Nat.shiftLeft 1 8189)), 0, ((Nat.shiftLeft 1 13034))], [⟨(some 0), 6102, 14, false, 1303⟩, ⟨(some 1), 10718, 2, false, 1120⟩, ⟨(some 3), 9389, 7, true, 3507⟩, ⟨(some 6), 21588, 3, false, 1987⟩, ⟨(some 9), 7898, 10, true, 7729⟩], 0x4000080000010080000400000000002000042000000002000000202000008000⟩,
    0⟩,
  ⟨⟨6405, 0, []⟩,
    ⟨6405, rawLanesWithFallback 6405 0 #v[((Nat.shiftLeft 1 12447) ||| (Nat.shiftLeft 1 36444)), (decodePositions 5 0x5422066da0c280182b800d4), ((Nat.shiftLeft 1 8650) ||| (Nat.shiftLeft 1 12448) ||| (Nat.shiftLeft 1 31964)), ((Nat.shiftLeft 1 21107) ||| (Nat.shiftLeft 1 24654)), (decodePositions 6 0x4c4585e8a0af121508829330282f), ((Nat.shiftLeft 1 21351) ||| (Nat.shiftLeft 1 24654)), ((Nat.shiftLeft 1 12439) ||| (Nat.shiftLeft 1 12448) ||| (Nat.shiftLeft 1 12520)), (decodePositions 4 0x11cb819f902784834ff), 0, ((Nat.shiftLeft 1 24202)), ((Nat.shiftLeft 1 22529) ||| (Nat.shiftLeft 1 24654) ||| (Nat.shiftLeft 1 26016)), ((Nat.shiftLeft 1 12448) ||| (Nat.shiftLeft 1 31964)), (decodePositions 5 0x988b0a6e814bf8187403057), ((Nat.shiftLeft 1 24654)), ((Nat.shiftLeft 1 17844) ||| (Nat.shiftLeft 1 22399) ||| (Nat.shiftLeft 1 32409)), ((Nat.shiftLeft 1 3727) ||| (Nat.shiftLeft 1 12448) ||| (Nat.shiftLeft 1 31964)), ((Nat.shiftLeft 1 21680) ||| (Nat.shiftLeft 1 24654)), (decodePositions 7 0x25be42a1105266066da0c280182b800d4), ((Nat.shiftLeft 1 12448) ||| (Nat.shiftLeft 1 31964)), ((Nat.shiftLeft 1 22399)), ((Nat.shiftLeft 1 21696) ||| (Nat.shiftLeft 1 24654) ||| (Nat.shiftLeft 1 31945)), ((Nat.shiftLeft 1 12448) ||| (Nat.shiftLeft 1 23278) ||| (Nat.shiftLeft 1 38649)), 0, ((Nat.shiftLeft 1 21538) ||| (Nat.shiftLeft 1 21826) ||| (Nat.shiftLeft 1 38352))], [⟨(some 0), 6097, 3, false, 3094⟩, ⟨(some 1), 10707, 11, false, 1891⟩, ⟨(some 2), 8800, 4, false, 8152⟩, ⟨(some 3), 9406, 7, true, 165⟩, ⟨(some 4), 6987, 0, false, 6987⟩, ⟨(some 5), 1370, 4, true, 308⟩, ⟨(some 7), 26588, 1, false, 17612⟩, ⟨(some 8), 36044, 4, false, 8929⟩, ⟨(some 9), 7911, 0, false, 7911⟩], 0x68000030440400100240600a09002030008002801000448180a025281018024040⟩,
    0⟩,
  ⟨⟨6416, 0, []⟩,
    ⟨6416, rawLanesWithFallback 6416 0 #v[0, (decodePositions 4 0x136922370846d505215), ((Nat.shiftLeft 1 21105)), 0, ((Nat.shiftLeft 1 21570) ||| (Nat.shiftLeft 1 26416) ||| (Nat.shiftLeft 1 36266)), 0, ((Nat.shiftLeft 1 36266)), ((Nat.shiftLeft 1 12466)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22580)), 0, 0, 0, ((Nat.shiftLeft 1 26444) ||| (Nat.shiftLeft 1 28816)), ((Nat.shiftLeft 1 28816)), 0, 0, ((Nat.shiftLeft 1 36266))], [⟨(some 0), 6085, 12, true, 3405⟩, ⟨(some 2), 8819, 0, false, 8819⟩, ⟨(some 3), 9420, 7, true, 1820⟩, ⟨(some 4), 7029, 0, false, 7029⟩, ⟨(some 6), 21507, 10, false, 9286⟩, ⟨(some 8), 36008, 1, true, 747⟩, ⟨(some 9), 7855, 14, false, 7659⟩], 0x100000000200100000000080000000000000000000001008000041200100301000⟩,
    0⟩,
  ⟨⟨6417, 0, []⟩,
    ⟨6417, rawLanesWithFallback 6417 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15607)), 0, 0, ((Nat.shiftLeft 1 15273)), 0, 0, 0, 0, 0], [⟨(some 2), 8818, 0, false, 8818⟩, ⟨(some 8), 36009, 1, false, 767⟩], 0x200000040000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6422, 0, []⟩,
    ⟨6422, rawLanesWithFallback 6422 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35427) ||| (Nat.shiftLeft 1 39010)), 0, 0, ((Nat.shiftLeft 1 19359) ||| (Nat.shiftLeft 1 38923)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21011) ||| (Nat.shiftLeft 1 39034)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6524) ||| (Nat.shiftLeft 1 18354)), 0, 0], [⟨(some 8), 36014, 1, false, 747⟩, ⟨(some 9), 7853, 10, true, 7659⟩], 0x2000000000000060000000000000000001000000008000000000000000000⟩,
    0⟩,
  ⟨⟨6427, 0, []⟩,
    ⟨6427, rawLanesWithFallback 6427 0 #v[0, ((Nat.shiftLeft 1 23267)), ((Nat.shiftLeft 1 23267)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32244)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23267)), 0, 0], [⟨(some 0), 6075, 0, false, 6075⟩, ⟨(some 9), 7861, 7, true, 6932⟩], 0x2000000000000000000000000002000000000000000000000000100200000⟩,
    0⟩,
  ⟨⟨6441, 0, []⟩,
    ⟨6441, rawLanesWithFallback 6441 0 #v[0, 0, 0, ((Nat.shiftLeft 1 16805)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16805)), 0, 0, 0, ((Nat.shiftLeft 1 16805) ||| (Nat.shiftLeft 1 31762)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10762, 11, false, 2126⟩, ⟨(some 3), 9369, 13, false, 177⟩], 0x5000000000010000000000000000000800000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_31_checked : apcqiReplayRows9_31.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_31_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_31 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_31_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
