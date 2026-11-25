module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_10 : List RawMixedReplayRow := [
  ⟨⟨1197, 0, []⟩,
    ⟨1197, rawLanesWithFallback 1197 0 #v[((Nat.shiftLeft 1 11254)), 0, ((Nat.shiftLeft 1 3799)), ((Nat.shiftLeft 1 36576)), ((Nat.shiftLeft 1 36569)), 0, ((Nat.shiftLeft 1 3799) ||| (Nat.shiftLeft 1 36569)), ((Nat.shiftLeft 1 10172)), 0, ((Nat.shiftLeft 1 7353)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6301) ||| (Nat.shiftLeft 1 26515)), ((Nat.shiftLeft 1 3799) ||| (Nat.shiftLeft 1 7353)), (decodePositions 5 0x7ab00f09805d740290803ac), ((Nat.shiftLeft 1 21330)), ((Nat.shiftLeft 1 27594)), ((Nat.shiftLeft 1 1313) ||| (Nat.shiftLeft 1 6346)), 0, 0, 0, 0], [⟨(some 2), 3971, 10, false, 1138⟩, ⟨(some 3), 4740, 10, false, 1820⟩, ⟨(some 4), 1891, 0, false, 1891⟩, ⟨(some 5), 20996, 10, false, 8929⟩, ⟨(some 7), 6117, 0, false, 6117⟩, ⟨(some 8), 848, 0, false, 848⟩, ⟨(some 9), 32876, 15, false, 6446⟩], 0x8104010051021008000000000000040000804800001004002000040⟩,
    0⟩,
  ⟨⟨1217, 0, []⟩,
    ⟨1217, rawLanesWithFallback 1217 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 817)), 0, 0, 0, 0], [⟨(some 3), 4532, 0, true, 2588⟩], 0x200000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1225, 0, []⟩,
    ⟨1225, rawLanesWithFallback 1225 0 #v[((Nat.shiftLeft 1 15822)), 0, ((Nat.shiftLeft 1 2314)), 0, (decodePositions 4 0x107d419f64042380502), 0, (decodePositions 5 0x9994107d41e2f00b2800847), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10403)), ((Nat.shiftLeft 1 15823)), ((Nat.shiftLeft 1 15822)), 0, ((Nat.shiftLeft 1 791)), 0, 0, ((Nat.shiftLeft 1 1421)), 0, ((Nat.shiftLeft 1 15823) ||| (Nat.shiftLeft 1 31928))], [⟨(some 0), 1197, 0, false, 1197⟩, ⟨(some 1), 15625, 2, true, 343⟩, ⟨(some 2), 4243, 10, false, 1405⟩, ⟨(some 4), 1482, 7, true, 38⟩, ⟨(some 7), 6327, 11, true, 6183⟩, ⟨(some 8), 1230, 0, false, 1230⟩, ⟨(some 9), 32965, 12, true, 1241⟩], 0x14000010000000200000400401000000000000000000014180022a00000800004⟩,
    0⟩,
  ⟨⟨1230, 0, []⟩,
    ⟨1230, rawLanesWithFallback 1230 0 #v[((Nat.shiftLeft 1 1043) ||| (Nat.shiftLeft 1 20894) ||| (Nat.shiftLeft 1 27277)), 0, ((Nat.shiftLeft 1 34440)), 0, ((Nat.shiftLeft 1 32358)), ((Nat.shiftLeft 1 3794)), ((Nat.shiftLeft 1 1082)), ((Nat.shiftLeft 1 22288)), ((Nat.shiftLeft 1 1370) ||| (Nat.shiftLeft 1 34638) ||| (Nat.shiftLeft 1 37635)), ((Nat.shiftLeft 1 7193)), 0, ((Nat.shiftLeft 1 977)), ((Nat.shiftLeft 1 31979)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2131) ||| (Nat.shiftLeft 1 31979)), 0, 0, 0, 0, 0], [⟨(some 0), 1193, 0, false, 1193⟩, ⟨(some 1), 15630, 11, false, 1182⟩, ⟨(some 4), 1475, 0, false, 1475⟩, ⟨(some 6), 26480, 6, true, 1427⟩, ⟨(some 8), 1225, 0, false, 1225⟩, ⟨(some 9), 32960, 6, true, 1245⟩], 0x10080000000000000400800001002240082000200200001000402⟩,
    0⟩,
  ⟨⟨1239, 0, []⟩,
    ⟨1239, rawLanesWithFallback 1239 0 #v[0, ((Nat.shiftLeft 1 7156)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 1242, 0, false, 1242⟩], 0x100000⟩,
    0⟩,
  ⟨⟨1241, 0, []⟩,
    ⟨1241, rawLanesWithFallback 1241 0 #v[((Nat.shiftLeft 1 6064)), ((Nat.shiftLeft 1 1436) ||| (Nat.shiftLeft 1 6649)), 0, ((Nat.shiftLeft 1 9634)), ((Nat.shiftLeft 1 1436)), (decodePositions 5 0x7b10054c40968802b50033e), ((Nat.shiftLeft 1 9463)), ((Nat.shiftLeft 1 1115) ||| (Nat.shiftLeft 1 38875)), 0, ((Nat.shiftLeft 1 6678) ||| (Nat.shiftLeft 1 9463)), ((Nat.shiftLeft 1 2765) ||| (Nat.shiftLeft 1 9634)), ((Nat.shiftLeft 1 4379)), ((Nat.shiftLeft 1 11498)), ((Nat.shiftLeft 1 39307)), ((Nat.shiftLeft 1 1115) ||| (Nat.shiftLeft 1 2765)), 0, ((Nat.shiftLeft 1 9547)), ((Nat.shiftLeft 1 2042)), 0, 0, 0, ((Nat.shiftLeft 1 2042)), 0, (decodePositions 5 0x75fc0ca340f73c150501a16)], [⟨(some 0), 1182, 0, false, 1182⟩, ⟨(some 1), 15641, 11, false, 1193⟩, ⟨(some 2), 4238, 10, false, 2816⟩, ⟨(some 3), 4487, 0, true, 2577⟩, ⟨(some 6), 26477, 4, true, 899⟩, ⟨(some 7), 6323, 0, false, 6323⟩, ⟨(some 8), 1245, 0, false, 1245⟩, ⟨(some 9), 32957, 1, false, 7136⟩], 0x408000400000000000840000042001002004021010000140080700201000201200⟩,
    0⟩,
  ⟨⟨1242, 0, []⟩,
    ⟨1242, rawLanesWithFallback 1242 0 #v[0, ((Nat.shiftLeft 1 1971)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4224, 0, false, 4224⟩], 0x4000⟩,
    0⟩,
  ⟨⟨1245, 0, []⟩,
    ⟨1245, rawLanesWithFallback 1245 0 #v[0, ((Nat.shiftLeft 1 723) ||| (Nat.shiftLeft 1 12320)), ((Nat.shiftLeft 1 17298)), 0, 0, 0, ((Nat.shiftLeft 1 19062)), 0, 0, 0, ((Nat.shiftLeft 1 12391)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7187) ||| (Nat.shiftLeft 1 17298)), 0, 0, ((Nat.shiftLeft 1 17298)), 0, ((Nat.shiftLeft 1 12320) ||| (Nat.shiftLeft 1 22278))], [⟨(some 0), 1177, 10, true, 343⟩, ⟨(some 3), 4468, 14, true, 1099⟩, ⟨(some 4), 1479, 0, false, 1479⟩, ⟨(some 5), 21431, 7, false, 7389⟩, ⟨(some 8), 1241, 0, false, 1241⟩, ⟨(some 9), 32974, 1, false, 7141⟩], 0x4000080000018000000000000000000001000000000001000000000008201000⟩,
    0⟩,
  ⟨⟨1257, 0, []⟩,
    ⟨1257, rawLanesWithFallback 1257 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38157)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32935, 2, true, 6229⟩], 0x800000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1259, 0, []⟩,
    ⟨1259, rawLanesWithFallback 1259 0 #v[0, ((Nat.shiftLeft 1 2792) ||| (Nat.shiftLeft 1 35017)), ((Nat.shiftLeft 1 3430)), ((Nat.shiftLeft 1 5570)), ((Nat.shiftLeft 1 22955) ||| (Nat.shiftLeft 1 33028)), ((Nat.shiftLeft 1 1151)), ((Nat.shiftLeft 1 38740)), ((Nat.shiftLeft 1 5570)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1151)), 0, 0, 0, 0, ((Nat.shiftLeft 1 35623)), 0, 0], [⟨(some 0), 1167, 0, false, 1167⟩, ⟨(some 1), 15659, 2, true, 995⟩, ⟨(some 2), 4267, 10, false, 1436⟩, ⟨(some 3), 4500, 10, true, 1820⟩, ⟨(some 8), 1208, 6, false, 182⟩], 0x20000000000000200000000000000000000000108000121001000900000⟩,
    0⟩,
  ⟨⟨1262, 0, []⟩,
    ⟨1262, rawLanesWithFallback 1262 0 #v[0, ((Nat.shiftLeft 1 1250)), ((Nat.shiftLeft 1 3551) ||| (Nat.shiftLeft 1 6752) ||| (Nat.shiftLeft 1 9836)), 0, ((Nat.shiftLeft 1 3551)), 0, ((Nat.shiftLeft 1 3128) ||| (Nat.shiftLeft 1 6752) ||| (Nat.shiftLeft 1 14891)), ((Nat.shiftLeft 1 4288)), 0, ((Nat.shiftLeft 1 26864)), 0, ((Nat.shiftLeft 1 2056)), ((Nat.shiftLeft 1 1346) ||| (Nat.shiftLeft 1 3128) ||| (Nat.shiftLeft 1 8766)), 0, 0, ((Nat.shiftLeft 1 8766)), 0, ((Nat.shiftLeft 1 9836) ||| (Nat.shiftLeft 1 30132)), ((Nat.shiftLeft 1 6722) ||| (Nat.shiftLeft 1 6752) ||| (Nat.shiftLeft 1 8766)), 0, 0, ((Nat.shiftLeft 1 4298)), 0, ((Nat.shiftLeft 1 526) ||| (Nat.shiftLeft 1 5820))], [⟨(some 0), 1162, 0, false, 1162⟩, ⟨(some 1), 15662, 2, true, 983⟩, ⟨(some 2), 4263, 0, true, 2747⟩, ⟨(some 3), 4510, 10, false, 2663⟩, ⟨(some 4), 1495, 0, false, 1495⟩, ⟨(some 5), 21432, 6, false, 1495⟩, ⟨(some 6), 26450, 9, false, 2663⟩, ⟨(some 7), 6272, 6, true, 2747⟩, ⟨(some 8), 1223, 1, true, 983⟩, ⟨(some 9), 32930, 6, false, 1162⟩], 0x110000010000018200800040000000620008000100000815000001000064001000⟩,
    0⟩,
  ⟨⟨1263, 0, []⟩,
    ⟨1263, rawLanesWithFallback 1263 0 #v[((Nat.shiftLeft 1 8597)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1389)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 797)), 0, 0, 0], [⟨(some 0), 1163, 0, false, 1163⟩, ⟨(some 3), 4511, 0, true, 2721⟩, ⟨(some 9), 32931, 6, false, 6202⟩], 0x100000000000000000000000000000000008000000000000000000002⟩,
    0⟩
]

private theorem apcqiReplayRows9_10_checked : apcqiReplayRows9_10.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_10_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_10 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_10_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
