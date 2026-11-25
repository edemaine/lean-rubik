module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_40 : List RawMixedReplayRow := [
  ⟨⟨11828, 0, []⟩,
    ⟨11828, rawLanesWithFallback 11828 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33661)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 21671, 13, true, 2073⟩], 0x8000000000000000000000⟩,
    0⟩,
  ⟨⟨11855, 0, []⟩,
    ⟨11855, rawLanesWithFallback 11855 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17264)), 0, 0, 0, 0, ((Nat.shiftLeft 1 20150)), ((Nat.shiftLeft 1 18418) ||| (Nat.shiftLeft 1 20150)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20150))], [⟨(some 1), 5372, 0, false, 5372⟩, ⟨(some 8), 13278, 6, true, 2357⟩], 0x8000000000000000000000000000004008000000000008000000000000000000⟩,
    0⟩,
  ⟨⟨11920, 0, []⟩,
    ⟨11920, rawLanesWithFallback 11920 0 #v[0, 0, 0, (decodePositions 7 0x1c2c832548489a0594008b2c0d5800b16), 0, ((Nat.shiftLeft 1 29261) ||| (Nat.shiftLeft 1 35639)), 0, 0, ((Nat.shiftLeft 1 19059) ||| (Nat.shiftLeft 1 31343)), 0, ((Nat.shiftLeft 1 13622)), ((Nat.shiftLeft 1 29636) ||| (Nat.shiftLeft 1 35423)), ((Nat.shiftLeft 1 25776)), 0, ((Nat.shiftLeft 1 8947) ||| (Nat.shiftLeft 1 11424) ||| (Nat.shiftLeft 1 39325)), ((Nat.shiftLeft 1 5423)), 0, 0, 0, ((Nat.shiftLeft 1 3843) ||| (Nat.shiftLeft 1 4481)), 0, 0, ((Nat.shiftLeft 1 17206) ||| (Nat.shiftLeft 1 33724)), 0], [⟨(some 0), 12103, 3, false, 5441⟩, ⟨(some 1), 5441, 0, false, 5441⟩, ⟨(some 2), 31367, 8, false, 19833⟩, ⟨(some 4), 19833, 0, false, 19833⟩, ⟨(some 8), 13117, 2, false, 5441⟩, ⟨(some 9), 22013, 4, false, 5441⟩], 0x8080000040800000000401808000080488000040200000101000c0800000000⟩,
    0⟩,
  ⟨⟨12208, 0, []⟩,
    ⟨12208, rawLanesWithFallback 12208 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7916)), 0, 0, ((Nat.shiftLeft 1 7916)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 38896, 1, false, 400⟩], 0x8000000040000000000000000000000000000⟩,
    0⟩,
  ⟨⟨12308, 0, []⟩,
    ⟨12308, rawLanesWithFallback 12308 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10965) ||| (Nat.shiftLeft 1 11508)), ((Nat.shiftLeft 1 3031) ||| (Nat.shiftLeft 1 36580)), ((Nat.shiftLeft 1 13255) ||| (Nat.shiftLeft 1 26276)), ((Nat.shiftLeft 1 1435) ||| (Nat.shiftLeft 1 6756)), ((Nat.shiftLeft 1 2675)), 0, ((Nat.shiftLeft 1 26899)), ((Nat.shiftLeft 1 26219)), 0, (decodePositions 5 0x70430dbce1a44c2d3f84970), 0, 0, ((Nat.shiftLeft 1 2701) ||| (Nat.shiftLeft 1 11745)), ((Nat.shiftLeft 1 26899)), ((Nat.shiftLeft 1 16267)), ((Nat.shiftLeft 1 1435) ||| (Nat.shiftLeft 1 28644)), ((Nat.shiftLeft 1 11069) ||| (Nat.shiftLeft 1 16267))], [⟨(some 2), 32938, 7, true, 5849⟩, ⟨(some 4), 17461, 9, true, 6814⟩, ⟨(some 5), 13268, 12, true, 6814⟩, ⟨(some 7), 10845, 0, true, 5849⟩, ⟨(some 8), 12242, 6, false, 316⟩, ⟨(some 9), 21431, 7, false, 7389⟩], 0x600801002008000000022000080100000800800840204800000000000000000000⟩,
    0⟩,
  ⟨⟨12316, 0, []⟩,
    ⟨12316, rawLanesWithFallback 12316 0 #v[0, (decodePositions 6 0x4da8889ec109c21f1cc11b780b64), 0, (decodePositions 4 0x11812227e034808255e), (decodePositions 11 0x227d044f606eb90cb1018b282670014700249c0474806240010c), (decodePositions 9 0x89f810df6214ec3765869010c71a15d9828c080a19), (decodePositions 8 0x139b426d4444f6074500c6de08a64069200b64), 0, (decodePositions 5 0x8a2210d3a1a40418bb024ed), (decodePositions 5 0x65880c59413380144c011d2), ((Nat.shiftLeft 1 6229)), ((Nat.shiftLeft 1 5181) ||| (Nat.shiftLeft 1 16696)), (decodePositions 9 0x89f4113d81bae432c6865880c5941338008fe011d2), ((Nat.shiftLeft 1 28531)), (decodePositions 7 0x227e0429d874580d20218a202cb3014bc), (decodePositions 8 0x113d82167c31dc062be09d6e0a4400a1e810fc), 0, ((Nat.shiftLeft 1 11315) ||| (Nat.shiftLeft 1 26910)), (decodePositions 5 0x7c730dee21bae422ff825d4), ((Nat.shiftLeft 1 6229)), 0, ((Nat.shiftLeft 1 10033) ||| (Nat.shiftLeft 1 25134) ||| (Nat.shiftLeft 1 37753)), 0, (decodePositions 7 0x1d1b4348f065880c59417e982670011d2)], [⟨(some 0), 14471, 3, false, 7408⟩, ⟨(some 2), 32980, 6, true, 5854⟩, ⟨(some 3), 38044, 1, false, 2076⟩, ⟨(some 4), 17403, 9, true, 5854⟩, ⟨(some 5), 13276, 10, true, 5854⟩, ⟨(some 7), 10882, 0, true, 5854⟩, ⟨(some 8), 12335, 6, false, 7408⟩, ⟨(some 9), 21400, 7, false, 7408⟩], 0x2600002c000010ca00c000491920042300400201850200096310738c8400138000⟩,
    0⟩,
  ⟨⟨12329, 0, []⟩,
    ⟨12329, rawLanesWithFallback 12329 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 24191)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5320) ||| (Nat.shiftLeft 1 28494) ||| (Nat.shiftLeft 1 32643)), 0, ((Nat.shiftLeft 1 28785)), 0, 0, 0, ((Nat.shiftLeft 1 27665) ||| (Nat.shiftLeft 1 29521)), 0, 0, ((Nat.shiftLeft 1 32945)), ((Nat.shiftLeft 1 5315)), 0, ((Nat.shiftLeft 1 24191)), 0, 0], [⟨(some 0), 14454, 14, false, 1820⟩, ⟨(some 1), 7397, 0, false, 7397⟩, ⟨(some 4), 17420, 13, true, 5828⟩, ⟨(some 8), 12318, 6, false, 2356⟩], 0x20004008000000040400000000008000120000000000000400000000000⟩,
    0⟩,
  ⟨⟨12573, 0, []⟩,
    ⟨12573, rawLanesWithFallback 12573 0 #v[0, ((Nat.shiftLeft 1 33615)), 0, 0, ((Nat.shiftLeft 1 26650)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8286) ||| (Nat.shiftLeft 1 18126) ||| (Nat.shiftLeft 1 26119)), 0, (decodePositions 5 0x8c3e0dee01981c21460083d), ((Nat.shiftLeft 1 17036) ||| (Nat.shiftLeft 1 28528)), 0, 0, ((Nat.shiftLeft 1 6199) ||| (Nat.shiftLeft 1 26119)), 0, ((Nat.shiftLeft 1 26650) ||| (Nat.shiftLeft 1 33615)), ((Nat.shiftLeft 1 18427) ||| (Nat.shiftLeft 1 30734)), 0, ((Nat.shiftLeft 1 18845)), ((Nat.shiftLeft 1 18126) ||| (Nat.shiftLeft 1 22656)), 0, ((Nat.shiftLeft 1 17036) ||| (Nat.shiftLeft 1 28528))], [⟨(some 2), 32758, 15, false, 7124⟩, ⟨(some 3), 37683, 1, false, 1358⟩, ⟨(some 4), 17560, 13, true, 6040⟩, ⟨(some 5), 13053, 12, true, 6040⟩, ⟨(some 6), 10412, 2, false, 1358⟩, ⟨(some 9), 20926, 5, true, 1292⟩], 0x40000600080010802000010000000008060000180000000000002000000008000⟩,
    0⟩,
  ⟨⟨12676, 0, []⟩,
    ⟨12676, rawLanesWithFallback 12676 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 8078)), 0, ((Nat.shiftLeft 1 9928)), 0, 0, 0, 0, ((Nat.shiftLeft 1 25361)), ((Nat.shiftLeft 1 8078) ||| (Nat.shiftLeft 1 8128) ||| (Nat.shiftLeft 1 28354)), 0, 0, ((Nat.shiftLeft 1 7378) ||| (Nat.shiftLeft 1 8128)), ((Nat.shiftLeft 1 20225)), ((Nat.shiftLeft 1 17671) ||| (Nat.shiftLeft 1 30477)), ((Nat.shiftLeft 1 13785)), 0, ((Nat.shiftLeft 1 30342)), 0, 0, 0], [⟨(some 0), 14951, 14, true, 7007⟩, ⟨(some 8), 12455, 1, true, 7007⟩, ⟨(some 9), 21275, 5, true, 7007⟩], 0x4000010000120040400000202004000000000010000020000000000000⟩,
    0⟩,
  ⟨⟨12690, 0, []⟩,
    ⟨12690, rawLanesWithFallback 12690 0 #v[((Nat.shiftLeft 1 17226)), 0, 0, 0, 0, ((Nat.shiftLeft 1 17226)), 0, ((Nat.shiftLeft 1 17226)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17226)), 0, 0, ((Nat.shiftLeft 1 22527)), 0], [⟨(some 3), 37810, 15, false, 1405⟩, ⟨(some 6), 10170, 12, false, 316⟩, ⟨(some 7), 11134, 11, false, 7136⟩, ⟨(some 9), 21285, 4, true, 9657⟩], 0x400000008000000000000000000000000000000008000004000000000000010⟩,
    0⟩,
  ⟨⟨12866, 0, []⟩,
    ⟨12866, rawLanesWithFallback 12866 0 #v[0, 0, 0, (decodePositions 5 0x6e440cac4190c03146057dc), ((Nat.shiftLeft 1 26102)), ((Nat.shiftLeft 1 28184) ||| (Nat.shiftLeft 1 40239)), ((Nat.shiftLeft 1 36624) ||| (Nat.shiftLeft 1 39523)), 0, (decodePositions 4 0x1151c1e6103b6306430), ((Nat.shiftLeft 1 39523) ||| (Nat.shiftLeft 1 40277)), (decodePositions 8 0xf3541db003716869940cbac195ac2bf78500e), 0, ((Nat.shiftLeft 1 26057) ||| (Nat.shiftLeft 1 26102) ||| (Nat.shiftLeft 1 36624)), 0, (decodePositions 5 0x9b05108aa1b8b432b285869), 0, ((Nat.shiftLeft 1 28184) ||| (Nat.shiftLeft 1 31905)), 0, 0, ((Nat.shiftLeft 1 20220) ||| (Nat.shiftLeft 1 27033)), 0, 0, ((Nat.shiftLeft 1 22400) ||| (Nat.shiftLeft 1 40239)), ((Nat.shiftLeft 1 20221) ||| (Nat.shiftLeft 1 28246) ||| (Nat.shiftLeft 1 40277))], [⟨(some 0), 14754, 12, false, 1138⟩, ⟨(some 1), 7898, 10, true, 7729⟩, ⟨(some 2), 32549, 13, false, 6814⟩, ⟨(some 3), 37478, 13, false, 1891⟩, ⟨(some 6), 10707, 11, false, 1891⟩, ⟨(some 8), 12585, 8, false, 6401⟩, ⟨(some 9), 21599, 9, false, 6401⟩], 0x408810000001000000000c0000500000c000240014040008090200402000000000⟩,
    0⟩,
  ⟨⟨12928, 0, []⟩,
    ⟨12928, rawLanesWithFallback 12928 0 #v[0, ((Nat.shiftLeft 1 25360) ||| (Nat.shiftLeft 1 28200) ||| (Nat.shiftLeft 1 31039)), 0, ((Nat.shiftLeft 1 27836)), ((Nat.shiftLeft 1 22977)), ((Nat.shiftLeft 1 27836)), ((Nat.shiftLeft 1 26116) ||| (Nat.shiftLeft 1 27203)), (decodePositions 5 0x6ef80c62a07e5806b600be5), ((Nat.shiftLeft 1 27836)), (decodePositions 5 0x97140dc501852814a0805e9), ((Nat.shiftLeft 1 27836)), ((Nat.shiftLeft 1 28200)), (decodePositions 4 0xdc9e1b8a0370306346), 0, ((Nat.shiftLeft 1 27836)), 0, (decodePositions 6 0x385d86ef80dbba1a5002c6901105), ((Nat.shiftLeft 1 16200) ||| (Nat.shiftLeft 1 28200) ||| (Nat.shiftLeft 1 31039)), ((Nat.shiftLeft 1 28391) ||| (Nat.shiftLeft 1 38676)), 0, ((Nat.shiftLeft 1 8069) ||| (Nat.shiftLeft 1 8086)), (decodePositions 4 0xf7681bf90375802941), 0, ((Nat.shiftLeft 1 3034) ||| (Nat.shiftLeft 1 31039))], [⟨(some 0), 14695, 9, false, 9286⟩, ⟨(some 1), 7875, 10, true, 7397⟩, ⟨(some 2), 32637, 15, false, 7169⟩, ⟨(some 3), 37456, 13, false, 448⟩, ⟨(some 4), 17853, 13, true, 6405⟩, ⟨(some 5), 13647, 12, true, 6405⟩, ⟨(some 6), 10764, 12, false, 448⟩, ⟨(some 7), 11489, 11, false, 7169⟩, ⟨(some 8), 12559, 9, true, 7397⟩, ⟨(some 9), 21507, 10, false, 9286⟩], 0x410000070080000a12840c00040000008010400120202002000401002000108000⟩,
    0⟩
]

private theorem apcqiReplayRows9_40_checked : apcqiReplayRows9_40.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_40_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_40 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_40_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
