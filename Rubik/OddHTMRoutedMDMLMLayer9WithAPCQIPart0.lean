module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_0 : List RawMixedReplayRow := [
  ⟨⟨0, 0, []⟩,
    ⟨0, rawLanesWithFallback 0 0 #v[0, ((Nat.shiftLeft 1 33650)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37794)), ((Nat.shiftLeft 1 29529)), 0, 0, 0, 0, ((Nat.shiftLeft 1 33650)), 0, 0, 0, ((Nat.shiftLeft 1 35137)), 0, 0], [⟨(some 0), 20, 0, false, 20⟩, ⟨(some 1), 15840, 3, false, 20⟩, ⟨(some 5), 22326, 1, false, 217⟩], 0x20000000000200000000000040004000000000000000000000000002000⟩,
    0⟩,
  ⟨⟨7, 0, []⟩,
    ⟨7, rawLanesWithFallback 7 0 #v[0, 0, 0, (decodePositions 8 0xa28e101a0201003f68019e202ea805c800521), 0, (decodePositions 9 0x92ac0c3f214ff428a384959080d01008005c8008d8), ((Nat.shiftLeft 1 1364)), 0, 0, ((Nat.shiftLeft 1 633) ||| (Nat.shiftLeft 1 1364) ||| (Nat.shiftLeft 1 2916)), 0, ((Nat.shiftLeft 1 20541)), 0, (decodePositions 7 0x22c903d2e0672c0c722101a004cc801b5), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28869) ||| (Nat.shiftLeft 1 31324)), 0, ((Nat.shiftLeft 1 599) ||| (Nat.shiftLeft 1 31560)), 0, ((Nat.shiftLeft 1 1364) ||| (Nat.shiftLeft 1 20541) ||| (Nat.shiftLeft 1 31340))], [⟨(some 0), 16, 0, false, 16⟩, ⟨(some 8), 4375, 7, true, 2996⟩, ⟨(some 9), 30487, 2, true, 2996⟩], 0x80000300000c0000000000000003010008000020000000100301000c0400000000⟩,
    0⟩,
  ⟨⟨11, 0, []⟩,
    ⟨11, rawLanesWithFallback 11 0 #v[(decodePositions 9 0x8e801159221c44261f84c380270002e7c05b6808dc), 0, (decodePositions 4 0x1159a21eac25b381128), ((Nat.shiftLeft 1 18816) ||| (Nat.shiftLeft 1 19674)), (decodePositions 4 0x1159a1ee5c25b383889), 0, ((Nat.shiftLeft 1 4392) ||| (Nat.shiftLeft 1 35533)), 0, 0, ((Nat.shiftLeft 1 31639) ||| (Nat.shiftLeft 1 35150) ||| (Nat.shiftLeft 1 35760)), 0, ((Nat.shiftLeft 1 35533) ||| (Nat.shiftLeft 1 35760)), (decodePositions 5 0x8acd0f72e167c01c4481128), 0, 0, ((Nat.shiftLeft 1 14473) ||| (Nat.shiftLeft 1 31639) ||| (Nat.shiftLeft 1 35760)), ((Nat.shiftLeft 1 228) ||| (Nat.shiftLeft 1 18816)), 0, (decodePositions 4 0xf72e12d9c0e8000b8d), 0, ((Nat.shiftLeft 1 16145)), ((Nat.shiftLeft 1 8830)), 0, (decodePositions 4 0x1176022b3437f704b67)], [⟨(some 0), 15, 11, false, 11⟩, ⟨(some 1), 15851, 8, false, 6620⟩, ⟨(some 2), 560, 0, true, 182⟩, ⟨(some 3), 683, 0, true, 471⟩, ⟨(some 4), 224, 11, true, 202⟩, ⟨(some 6), 27371, 1, true, 471⟩, ⟨(some 7), 7925, 1, true, 182⟩, ⟨(some 8), 4379, 7, false, 1487⟩, ⟨(some 9), 30491, 2, false, 1487⟩], 0xc0c00200002000a100000800c000006068200001a0000010080040c21105800612⟩,
    0⟩,
  ⟨⟨16, 0, []⟩,
    ⟨16, rawLanesWithFallback 16 0 #v[0, ((Nat.shiftLeft 1 20543)), 0, ((Nat.shiftLeft 1 2269)), 0, ((Nat.shiftLeft 1 23429)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20543) ||| (Nat.shiftLeft 1 39380)), 0, (decodePositions 4 0x102ec1ead8324483cc1), 0, ((Nat.shiftLeft 1 39380)), 0, 0, 0, ((Nat.shiftLeft 1 23085) ||| (Nat.shiftLeft 1 23429) ||| (Nat.shiftLeft 1 27382)), 0, 0, 0, ((Nat.shiftLeft 1 17348))], [⟨(some 8), 4384, 7, true, 1449⟩, ⟨(some 9), 30496, 2, true, 1449⟩], 0x40000000000c000000000040000300000c00000000000000020000040000200000⟩,
    0⟩,
  ⟨⟨20, 0, []⟩,
    ⟨20, rawLanesWithFallback 20 0 #v[0, ((Nat.shiftLeft 1 2443) ||| (Nat.shiftLeft 1 3559)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4388, 7, false, 2252⟩, ⟨(some 9), 30500, 2, false, 2252⟩], 0x300000⟩,
    0⟩,
  ⟨⟨25, 0, []⟩,
    ⟨25, rawLanesWithFallback 25 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25874)), ((Nat.shiftLeft 1 52) ||| (Nat.shiftLeft 1 25874)), 0, ((Nat.shiftLeft 1 25874)), 0, 0, ((Nat.shiftLeft 1 52)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25874)), 0, 0, 0], [⟨(some 2), 516, 12, false, 43⟩, ⟨(some 3), 637, 12, false, 157⟩, ⟨(some 7), 7975, 13, false, 943⟩, ⟨(some 9), 30505, 12, false, 476⟩], 0x100000000000000000200000000040004082000000000000000000000⟩,
    0⟩,
  ⟨⟨28, 0, []⟩,
    ⟨28, rawLanesWithFallback 28 0 #v[((Nat.shiftLeft 1 8203)), ((Nat.shiftLeft 1 10408)), 0, 0, (decodePositions 5 0x7627085680d69c16b00231b), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25991) ||| (Nat.shiftLeft 1 28384)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 119, 0, true, 33⟩, ⟨(some 1), 15868, 5, true, 1820⟩, ⟨(some 8), 4354, 7, true, 33⟩, ⟨(some 9), 30508, 2, true, 1820⟩], 0x20200000000000000000000000000000020600000001400⟩,
    0⟩,
  ⟨⟨33, 0, []⟩,
    ⟨33, rawLanesWithFallback 33 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21543)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31533)), 0, 0], [⟨(some 2), 515, 11, false, 471⟩, ⟨(some 5), 22371, 7, false, 3094⟩], 0x40000000000000000000000000000000200000000000000000000000000⟩,
    0⟩,
  ⟨⟨38, 0, []⟩,
    ⟨38, rawLanesWithFallback 38 0 #v[((Nat.shiftLeft 1 35957)), 0, 0, ((Nat.shiftLeft 1 35957)), 0, ((Nat.shiftLeft 1 35957)), 0, 0, 0, 0, ((Nat.shiftLeft 1 35957)), 0, ((Nat.shiftLeft 1 3245)), ((Nat.shiftLeft 1 5641)), ((Nat.shiftLeft 1 5641) ||| (Nat.shiftLeft 1 7129)), 0, ((Nat.shiftLeft 1 5641)), 0, 0, 0, ((Nat.shiftLeft 1 5641) ||| (Nat.shiftLeft 1 35957)), 0, ((Nat.shiftLeft 1 36819)), 0], [⟨(some 0), 106, 0, true, 70⟩, ⟨(some 2), 524, 11, false, 476⟩, ⟨(some 3), 626, 11, false, 450⟩, ⟨(some 4), 149, 0, false, 149⟩, ⟨(some 6), 27398, 7, false, 1429⟩, ⟨(some 8), 4356, 12, false, 756⟩], 0x8000300000000002000008004200000040000000000000800010000000010⟩,
    0⟩,
  ⟨⟨43, 0, []⟩,
    ⟨43, rawLanesWithFallback 43 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31083)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 22391, 7, false, 2351⟩], 0x10000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨53, 0, []⟩,
    ⟨53, rawLanesWithFallback 53 0 #v[0, ((Nat.shiftLeft 1 100)), 0, 0, ((Nat.shiftLeft 1 171)), 0, 0, 0, ((Nat.shiftLeft 1 577)), 0, ((Nat.shiftLeft 1 228)), 0, 0, ((Nat.shiftLeft 1 577)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 94, 0, true, 82⟩, ⟨(some 2), 528, 10, false, 122⟩, ⟨(some 6), 27413, 13, false, 1414⟩, ⟨(some 9), 30533, 2, true, 1436⟩], 0x4000000200000080000000040000000001000⟩,
    0⟩,
  ⟨⟨62, 0, []⟩,
    ⟨62, rawLanesWithFallback 62 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38881)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18792)), 0, 0, ((Nat.shiftLeft 1 673) ||| (Nat.shiftLeft 1 38881)), 0, 0, ((Nat.shiftLeft 1 18792)), 0, 0, 0, 0], [⟨(some 2), 550, 11, false, 344⟩, ⟨(some 7), 7956, 9, true, 1945⟩], 0x100000010000000080000000000000002000000000000000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_0_checked : apcqiReplayRows9_0.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_0_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_0 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
