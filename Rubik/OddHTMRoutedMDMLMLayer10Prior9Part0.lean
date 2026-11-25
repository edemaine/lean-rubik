module

public import Rubik.OddHTMRoutedMDMLMLayer10Prior8
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmForCoverRows9_0 : List RawMixedReplayRow := [
  ⟨⟨7, 0, []⟩,
    ⟨7, rawLanesWithFallback 7 0 #v[0, 0, 0, (decodePositions 14 0x4c28892ac0d5ca19cdc2d1784b650966a11f54082a00e5601ca002664015280148), 0, (decodePositions 19 0x25fcc46c8881da0ce6e192542fde05a2f0a61e12d94259a8493907e1004da4082a00e5601ca002694021a80148), ((Nat.shiftLeft 1 2916) ||| (Nat.shiftLeft 1 26420) ||| (Nat.shiftLeft 1 35636)), 0, 0, (decodePositions 8 0x1248222cd03f48878840e11219cd00144801c9), 0, ((Nat.shiftLeft 1 26420) ||| (Nat.shiftLeft 1 30852) ||| (Nat.shiftLeft 1 35636)), 0, (decodePositions 19 0x23a544612881da0ff901e2083766067370c73816e582d178540d0a6401310424ac846af07f200fda0015280148), 0, 0, 0, 0, 0, (decodePositions 8 0x11b221ee743c41064950a0aa124e41f8403ca5), 0, ((Nat.shiftLeft 1 28809) ||| (Nat.shiftLeft 1 30852)), 0, ((Nat.shiftLeft 1 457) ||| (Nat.shiftLeft 1 28809) ||| (Nat.shiftLeft 1 37441))], [⟨(some 0), 16, 0, false, 16⟩, ⟨(some 8), 4375, 7, true, 2996⟩, ⟨(some 9), 30487, 2, true, 2996⟩], 0x40400300000c040000000000000301000c000030100000180301000c0400000000⟩,
    0⟩,
  ⟨⟨11, 0, []⟩,
    ⟨11, rawLanesWithFallback 11 0 #v[((Nat.shiftLeft 1 4356) ||| (Nat.shiftLeft 1 23046)), 0, ((Nat.shiftLeft 1 8830) ||| (Nat.shiftLeft 1 37292)), 0, (decodePositions 5 0x9a9411368226c0439505b30), ((Nat.shiftLeft 1 228)), ((Nat.shiftLeft 1 30605)), 0, ((Nat.shiftLeft 1 32515)), ((Nat.shiftLeft 1 35146) ||| (Nat.shiftLeft 1 35252)), ((Nat.shiftLeft 1 32515)), ((Nat.shiftLeft 1 8830)), ((Nat.shiftLeft 1 13916) ||| (Nat.shiftLeft 1 30605) ||| (Nat.shiftLeft 1 34602)), 0, 0, 0, ((Nat.shiftLeft 1 11921) ||| (Nat.shiftLeft 1 35253) ||| (Nat.shiftLeft 1 39473)), ((Nat.shiftLeft 1 13916)), 0, 0, ((Nat.shiftLeft 1 39473) ||| (Nat.shiftLeft 1 39876)), 0, ((Nat.shiftLeft 1 228) ||| (Nat.shiftLeft 1 32515)), ((Nat.shiftLeft 1 35146) ||| (Nat.shiftLeft 1 35252))], [⟨(some 0), 15, 11, false, 11⟩, ⟨(some 1), 15851, 8, false, 6620⟩, ⟨(some 2), 560, 0, true, 182⟩, ⟨(some 3), 683, 0, true, 471⟩, ⟨(some 4), 224, 11, true, 202⟩, ⟨(some 5), 22325, 13, true, 202⟩, ⟨(some 7), 7925, 1, true, 182⟩, ⟨(some 8), 4379, 7, false, 1487⟩, ⟨(some 9), 30491, 2, false, 1487⟩], 0x2844000410000000080060000000040a800100180080010000400e00104000210⟩,
    0⟩,
  ⟨⟨16, 0, []⟩,
    ⟨16, rawLanesWithFallback 16 0 #v[0, ((Nat.shiftLeft 1 24492)), 0, (decodePositions 11 0x261044bf406c050c034139d824b284808089b00f2700ae900cf9), 0, (decodePositions 4 0xc42a14514289883f6d), 0, 0, 0, 0, 0, (decodePositions 6 0x1fc883ca40134800a9000de0018c), 0, (decodePositions 12 0x11dec2369c36028645d0c43a18068259803c9c02ba40270401fe00166), 0, ((Nat.shiftLeft 1 676) ||| (Nat.shiftLeft 1 2468)), 0, 0, 0, (decodePositions 14 0x4d1688ef61158e20b7c3d5b072690e12c19cd4322b83f6d079380574801fe00158), 0, ((Nat.shiftLeft 1 24484)), 0, (decodePositions 6 0x2fd205a0401348022dc00de0018c)], [⟨(some 8), 4384, 7, true, 1449⟩, ⟨(some 9), 30496, 2, true, 1449⟩], 0xc0000200000c0000000000c0000300000c000000000000000200000c0000200000⟩,
    0⟩,
  ⟨⟨20, 0, []⟩,
    ⟨20, rawLanesWithFallback 20 0 #v[0, ((Nat.shiftLeft 1 7232) ||| (Nat.shiftLeft 1 17298)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 0, 0, false, 0⟩, ⟨(some 7), 7941, 1, true, 165⟩], 0x81000⟩,
    0⟩,
  ⟨⟨25, 0, []⟩,
    ⟨25, rawLanesWithFallback 25 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30882)), ((Nat.shiftLeft 1 356)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 516, 12, false, 43⟩, ⟨(some 7), 7975, 13, false, 943⟩], 0x1000100000000000000000000⟩,
    0⟩,
  ⟨⟨28, 0, []⟩,
    ⟨28, rawLanesWithFallback 28 0 #v[((Nat.shiftLeft 1 4395)), (decodePositions 4 0xe3921a57427788128c), 0, 0, (decodePositions 13 0x925111da622b043dda0695d09a74121b01078813c30251802e5c04ef00606), 0, 0, ((Nat.shiftLeft 1 11708) ||| (Nat.shiftLeft 1 19792)), 0, ((Nat.shiftLeft 1 4748)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 119, 0, true, 33⟩, ⟨(some 1), 15868, 5, true, 1820⟩, ⟨(some 5), 22378, 7, false, 165⟩, ⟨(some 8), 4354, 7, true, 33⟩, ⟨(some 9), 30508, 2, true, 1820⟩], 0x20000000c0000064600000303002⟩,
    0⟩,
  ⟨⟨30, 0, []⟩,
    ⟨30, rawLanesWithFallback 30 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15450)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 513, 11, false, 479⟩], 0x80000000000000000000000⟩,
    0⟩,
  ⟨⟨33, 0, []⟩,
    ⟨33, rawLanesWithFallback 33 0 #v[((Nat.shiftLeft 1 30793) ||| (Nat.shiftLeft 1 33218)), 0, 0, ((Nat.shiftLeft 1 31296)), 0, ((Nat.shiftLeft 1 108) ||| (Nat.shiftLeft 1 7993) ||| (Nat.shiftLeft 1 28873)), 0, ((Nat.shiftLeft 1 18361)), ((Nat.shiftLeft 1 1512)), 0, ((Nat.shiftLeft 1 31296)), ((Nat.shiftLeft 1 2953)), (decodePositions 5 0x8a19113741eea83c7005427), ((Nat.shiftLeft 1 29856)), 0, 0, ((Nat.shiftLeft 1 1512)), ((Nat.shiftLeft 1 30245) ||| (Nat.shiftLeft 1 35353)), 0, 0, ((Nat.shiftLeft 1 108) ||| (Nat.shiftLeft 1 5972)), ((Nat.shiftLeft 1 11249)), ((Nat.shiftLeft 1 1512) ||| (Nat.shiftLeft 1 26811) ||| (Nat.shiftLeft 1 30793)), ((Nat.shiftLeft 1 23830) ||| (Nat.shiftLeft 1 30089) ||| (Nat.shiftLeft 1 30361))], [⟨(some 0), 108, 0, false, 108⟩, ⟨(some 2), 515, 11, false, 471⟩, ⟨(some 3), 631, 11, true, 343⟩, ⟨(some 4), 150, 0, false, 150⟩, ⟨(some 5), 22371, 7, false, 3094⟩, ⟨(some 6), 27393, 13, false, 2121⟩, ⟨(some 7), 7971, 8, false, 946⟩, ⟨(some 8), 4347, 7, false, 3629⟩], 0x4842400421000000009020000000201480100200004008000028000010000000a0⟩,
    0⟩,
  ⟨⟨38, 0, []⟩,
    ⟨38, rawLanesWithFallback 38 0 #v[0, ((Nat.shiftLeft 1 8762)), ((Nat.shiftLeft 1 3245)), 0, ((Nat.shiftLeft 1 5257) ||| (Nat.shiftLeft 1 35473) ||| (Nat.shiftLeft 1 35994)), 0, ((Nat.shiftLeft 1 4321)), ((Nat.shiftLeft 1 5114) ||| (Nat.shiftLeft 1 29280) ||| (Nat.shiftLeft 1 35957)), ((Nat.shiftLeft 1 35957)), 0, ((Nat.shiftLeft 1 19512)), ((Nat.shiftLeft 1 36820)), 0, 0, 0, 0, ((Nat.shiftLeft 1 365) ||| (Nat.shiftLeft 1 35957)), ((Nat.shiftLeft 1 3245) ||| (Nat.shiftLeft 1 6563)), 0, 0, 0, ((Nat.shiftLeft 1 34388)), ((Nat.shiftLeft 1 19512)), 0], [⟨(some 0), 106, 0, true, 70⟩, ⟨(some 1), 15878, 9, false, 1436⟩, ⟨(some 4), 149, 0, false, 149⟩, ⟨(some 5), 22380, 6, true, 757⟩, ⟨(some 6), 27398, 7, false, 1429⟩, ⟨(some 7), 7980, 13, false, 948⟩, ⟨(some 8), 4356, 12, false, 756⟩, ⟨(some 9), 30518, 6, true, 983⟩], 0x820000000000110180000000000000400800008010c1000024000080002000⟩,
    0⟩,
  ⟨⟨41, 0, []⟩,
    ⟨41, rawLanesWithFallback 41 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 109)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 629, 0, true, 387⟩], 0x1000000000000⟩,
    0⟩,
  ⟨⟨43, 0, []⟩,
    ⟨43, rawLanesWithFallback 43 0 #v[((Nat.shiftLeft 1 15196)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30363)), 0, 0, 0, 0, 0], [⟨(some 1), 15883, 3, false, 908⟩, ⟨(some 2), 504, 12, false, 25⟩], 0x100000000000000000000000000000000000000000000000008⟩,
    0⟩,
  ⟨⟨53, 0, []⟩,
    ⟨53, rawLanesWithFallback 53 0 #v[((Nat.shiftLeft 1 3838)), ((Nat.shiftLeft 1 114) ||| (Nat.shiftLeft 1 238) ||| (Nat.shiftLeft 1 16552)), 0, 0, 0, ((Nat.shiftLeft 1 3032)), 0, 0, ((Nat.shiftLeft 1 3032)), 0, ((Nat.shiftLeft 1 4581)), 0, 0, 0, ((Nat.shiftLeft 1 600)), 0, ((Nat.shiftLeft 1 600)), 0, 0, ((Nat.shiftLeft 1 3032)), 0, 0, 0, 0], [⟨(some 0), 94, 0, true, 82⟩, ⟨(some 1), 15893, 4, true, 1267⟩, ⟨(some 2), 528, 10, false, 122⟩, ⟨(some 6), 27413, 13, false, 1414⟩, ⟨(some 8), 4325, 10, false, 70⟩, ⟨(some 9), 30533, 2, true, 1436⟩], 0x8000000020000080000000001000000800000020000000000103008⟩,
    0⟩,
  ⟨⟨61, 0, []⟩,
    ⟨61, rawLanesWithFallback 61 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 651) ||| (Nat.shiftLeft 1 1418)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 30541, 2, false, 815⟩], 0x400000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨62, 0, []⟩,
    ⟨62, rawLanesWithFallback 62 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38343)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38343)), 0, 0, ((Nat.shiftLeft 1 2295)), 0, 0, 0, 0], [⟨(some 2), 550, 11, false, 344⟩, ⟨(some 7), 7956, 9, true, 1945⟩], 0x100000010000000000000000000000002000000000000000000000⟩,
    0⟩,
  ⟨⟨66, 0, []⟩,
    ⟨66, rawLanesWithFallback 66 0 #v[0, 0, 0, ((Nat.shiftLeft 1 602) ||| (Nat.shiftLeft 1 15745)), 0, ((Nat.shiftLeft 1 602) ||| (Nat.shiftLeft 1 15745)), 0, ((Nat.shiftLeft 1 602) ||| (Nat.shiftLeft 1 15745)), 0, 0, ((Nat.shiftLeft 1 602)), 0, 0, ((Nat.shiftLeft 1 602) ||| (Nat.shiftLeft 1 15745)), 0, 0, ((Nat.shiftLeft 1 602) ||| (Nat.shiftLeft 1 15745)), 0, 0, ((Nat.shiftLeft 1 602) ||| (Nat.shiftLeft 1 15745)), 0, 0, ((Nat.shiftLeft 1 602) ||| (Nat.shiftLeft 1 15745)), 0], [⟨(some 4), 185, 0, false, 185⟩, ⟨(some 5), 22366, 7, false, 185⟩], 0x10000000040000000600000001000000008000000040000300000c000000000⟩,
    0⟩,
  ⟨⟨70, 0, []⟩,
    ⟨70, rawLanesWithFallback 70 0 #v[(decodePositions 4 0xd08604bcc08890064d), 0, ((Nat.shiftLeft 1 34633)), ((Nat.shiftLeft 1 16805) ||| (Nat.shiftLeft 1 19474) ||| (Nat.shiftLeft 1 34656)), ((Nat.shiftLeft 1 3680) ||| (Nat.shiftLeft 1 18810)), ((Nat.shiftLeft 1 19474) ||| (Nat.shiftLeft 1 38763)), ((Nat.shiftLeft 1 18810)), 0, ((Nat.shiftLeft 1 34656)), ((Nat.shiftLeft 1 1850)), ((Nat.shiftLeft 1 29630)), 0, 0, (decodePositions 5 0x6de70d0861304810ec0064d), 0, 0, ((Nat.shiftLeft 1 19474)), ((Nat.shiftLeft 1 4129) ||| (Nat.shiftLeft 1 32442)), 0, ((Nat.shiftLeft 1 16805) ||| (Nat.shiftLeft 1 19474) ||| (Nat.shiftLeft 1 38763)), 0, 0, ((Nat.shiftLeft 1 19474)), 0], [⟨(some 0), 77, 10, false, 53⟩, ⟨(some 1), 15910, 5, true, 908⟩, ⟨(some 2), 535, 11, false, 343⟩, ⟨(some 3), 671, 11, false, 321⟩, ⟨(some 4), 182, 0, false, 182⟩, ⟨(some 6), 27430, 14, false, 321⟩, ⟨(some 7), 7962, 14, false, 343⟩, ⟨(some 8), 4342, 13, false, 53⟩, ⟨(some 9), 30550, 2, true, 908⟩], 0x20000000060001010100000030700000000880010000800403001600080000e⟩,
    0⟩,
  ⟨⟨91, 0, []⟩,
    ⟨91, rawLanesWithFallback 91 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 64)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 595, 12, true, 157⟩], 0x400000000000000⟩,
    0⟩,
  ⟨⟨102, 0, []⟩,
    ⟨102, rawLanesWithFallback 102 0 #v[((Nat.shiftLeft 1 586)), 0, 0, ((Nat.shiftLeft 1 586)), 0, ((Nat.shiftLeft 1 586)), 0, 0, ((Nat.shiftLeft 1 550) ||| (Nat.shiftLeft 1 586)), 0, 0, 0, 0, ((Nat.shiftLeft 1 550) ||| (Nat.shiftLeft 1 586)), ((Nat.shiftLeft 1 586)), 0, 0, 0, 0, ((Nat.shiftLeft 1 586)), ((Nat.shiftLeft 1 550) ||| (Nat.shiftLeft 1 586)), 0, ((Nat.shiftLeft 1 550) ||| (Nat.shiftLeft 1 586)), 0], [⟨(some 4), 198, 0, false, 198⟩, ⟨(some 5), 22416, 7, false, 198⟩], 0x100000200400000000000008010000000000000400000001000004000000020⟩,
    0⟩,
  ⟨⟨108, 0, []⟩,
    ⟨108, rawLanesWithFallback 108 0 #v[((Nat.shiftLeft 1 3340) ||| (Nat.shiftLeft 1 33220)), (decodePositions 5 0x8b3c113dc17fbc2f91047b8), ((Nat.shiftLeft 1 35644) ||| (Nat.shiftLeft 1 36650)), 0, 0, 0, ((Nat.shiftLeft 1 9480)), 0, ((Nat.shiftLeft 1 33220) ||| (Nat.shiftLeft 1 37201)), ((Nat.shiftLeft 1 3408) ||| (Nat.shiftLeft 1 3673)), ((Nat.shiftLeft 1 37201)), ((Nat.shiftLeft 1 9480) ||| (Nat.shiftLeft 1 33883)), ((Nat.shiftLeft 1 8322) ||| (Nat.shiftLeft 1 21407)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9480) ||| (Nat.shiftLeft 1 22866) ||| (Nat.shiftLeft 1 29257)), ((Nat.shiftLeft 1 35809) ||| (Nat.shiftLeft 1 37201)), ((Nat.shiftLeft 1 33220) ||| (Nat.shiftLeft 1 37201)), ((Nat.shiftLeft 1 72) ||| (Nat.shiftLeft 1 3408)), 0, ((Nat.shiftLeft 1 15778) ||| (Nat.shiftLeft 1 16002) ||| (Nat.shiftLeft 1 22866))], [⟨(some 0), 33, 0, false, 33⟩, ⟨(some 1), 15948, 3, false, 1820⟩, ⟨(some 2), 499, 2, true, 53⟩, ⟨(some 3), 715, 0, true, 157⟩, ⟨(some 4), 204, 12, false, 91⟩, ⟨(some 5), 22430, 7, true, 1999⟩, ⟨(some 6), 27468, 7, true, 2118⟩, ⟨(some 7), 8030, 7, false, 1279⟩, ⟨(some 8), 4432, 7, false, 1457⟩, ⟨(some 9), 30588, 12, false, 129⟩], 0x8000900880200500000000000000020408040241100000100000000100823208⟩,
    0⟩,
  ⟨⟨122, 0, []⟩,
    ⟨122, rawLanesWithFallback 122 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 724)), 0, 0, ((Nat.shiftLeft 1 18888)), 0, ((Nat.shiftLeft 1 1369)), 0, 0, ((Nat.shiftLeft 1 1369)), ((Nat.shiftLeft 1 724) ||| (Nat.shiftLeft 1 1369)), 0, ((Nat.shiftLeft 1 1369)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1369) ||| (Nat.shiftLeft 1 18888)), 0], [⟨(some 0), 138, 11, false, 122⟩, ⟨(some 2), 77, 10, false, 53⟩, ⟨(some 3), 581, 10, false, 171⟩, ⟨(some 4), 605, 11, true, 43⟩, ⟨(some 5), 22448, 9, true, 943⟩, ⟨(some 7), 8048, 9, true, 1279⟩], 0x48000000000000004000012010000000100000020000008000000000000000⟩,
    0⟩,
  ⟨⟨129, 0, []⟩,
    ⟨129, rawLanesWithFallback 129 0 #v[0, (decodePositions 5 0x5092027f2009ac002a80035), (decodePositions 9 0x13e10152c013c0022800301004f200154002680035), 0, ((Nat.shiftLeft 1 793) ||| (Nat.shiftLeft 1 1264) ||| (Nat.shiftLeft 1 33793)), ((Nat.shiftLeft 1 3510) ||| (Nat.shiftLeft 1 28632)), (decodePositions 5 0x89a410802145000722004f0), 0, ((Nat.shiftLeft 1 15603) ||| (Nat.shiftLeft 1 34493)), ((Nat.shiftLeft 1 26471) ||| (Nat.shiftLeft 1 28868)), ((Nat.shiftLeft 1 1383) ||| (Nat.shiftLeft 1 7853) ||| (Nat.shiftLeft 1 34412)), (decodePositions 5 0x13e10152c0265c002a80035), (decodePositions 6 0x44d2070c4009e000adc002a80035), 0, (decodePositions 4 0x1398619ef402b380305), ((Nat.shiftLeft 1 33793)), 0, ((Nat.shiftLeft 1 53)), (decodePositions 6 0x44d2084010c90018ad4284b03f52), ((Nat.shiftLeft 1 14832) ||| (Nat.shiftLeft 1 24877)), 0, ((Nat.shiftLeft 1 53) ||| (Nat.shiftLeft 1 85) ||| (Nat.shiftLeft 1 619)), (decodePositions 4 0x10d7a20f803a3283ee5), (decodePositions 4 0x1134821004009480055)], [⟨(some 0), 132, 12, false, 108⟩, ⟨(some 1), 15969, 5, false, 5897⟩, ⟨(some 3), 586, 11, true, 344⟩, ⟨(some 6), 27489, 1, true, 5385⟩, ⟨(some 8), 4737, 0, true, 3767⟩, ⟨(some 9), 30393, 11, true, 2361⟩], 0xc0181301000c018590000080181000600c010190040400184100600001a0301000⟩,
    0⟩,
  ⟨⟨131, 0, []⟩,
    ⟨131, rawLanesWithFallback 131 0 #v[((Nat.shiftLeft 1 34855)), 0, ((Nat.shiftLeft 1 34950)), 0, ((Nat.shiftLeft 1 4478)), 0, 0, ((Nat.shiftLeft 1 34855)), ((Nat.shiftLeft 1 30341) ||| (Nat.shiftLeft 1 34855)), 0, ((Nat.shiftLeft 1 413) ||| (Nat.shiftLeft 1 25064) ||| (Nat.shiftLeft 1 34855)), 0, ((Nat.shiftLeft 1 34950)), 0, (decodePositions 4 0x1104e1da1430f40019d), 0, ((Nat.shiftLeft 1 34855)), ((Nat.shiftLeft 1 4768)), ((Nat.shiftLeft 1 4768) ||| (Nat.shiftLeft 1 34950)), ((Nat.shiftLeft 1 34995)), 0, 0, ((Nat.shiftLeft 1 30341) ||| (Nat.shiftLeft 1 34855)), 0], [⟨(some 0), 135, 11, false, 131⟩, ⟨(some 1), 15971, 9, false, 6617⟩, ⟨(some 2), 80, 0, true, 62⟩, ⟨(some 3), 584, 0, true, 470⟩, ⟨(some 4), 608, 11, true, 82⟩, ⟨(some 5), 22445, 13, true, 5242⟩, ⟨(some 9), 30395, 2, false, 1847⟩], 0x20000000200180202000008000002000180000300400000040000000800008⟩,
    0⟩,
  ⟨⟨149, 0, []⟩,
    ⟨149, rawLanesWithFallback 149 0 #v[((Nat.shiftLeft 1 197) ||| (Nat.shiftLeft 1 10657) ||| (Nat.shiftLeft 1 35357)), (decodePositions 10 0x467f08b961031c0f9581e770267504c98064dc09ce80fdb), (decodePositions 4 0x107d418d20132601053), ((Nat.shiftLeft 1 8612)), ((Nat.shiftLeft 1 5021) ||| (Nat.shiftLeft 1 15944) ||| (Nat.shiftLeft 1 15958)), 0, ((Nat.shiftLeft 1 14978) ||| (Nat.shiftLeft 1 30821) ||| (Nat.shiftLeft 1 36529)), 0, 0, ((Nat.shiftLeft 1 6455) ||| (Nat.shiftLeft 1 33166)), ((Nat.shiftLeft 1 100)), 0, ((Nat.shiftLeft 1 822) ||| (Nat.shiftLeft 1 4059) ||| (Nat.shiftLeft 1 6455)), 0, 0, ((Nat.shiftLeft 1 822)), ((Nat.shiftLeft 1 8612)), ((Nat.shiftLeft 1 14978)), ((Nat.shiftLeft 1 15958) ||| (Nat.shiftLeft 1 30340)), 0, 0, (decodePositions 11 0x22e58387686f610de840fa1c1f2b03e4d079dc0e2b41c5402cba), 0, ((Nat.shiftLeft 1 28513))], [⟨(some 0), 238, 11, true, 182⟩, ⟨(some 1), 15989, 9, false, 5849⟩, ⟨(some 2), 38, 0, false, 38⟩, ⟨(some 7), 8099, 11, true, 5939⟩, ⟨(some 8), 4715, 10, false, 1175⟩, ⟨(some 9), 30365, 8, true, 985⟩], 0x200002830000000180200401000000008000009020000008180000600981107206⟩,
    0⟩,
  ⟨⟨150, 0, []⟩,
    ⟨150, rawLanesWithFallback 150 0 #v[(decodePositions 83 0x2720c4d78099f412aba252fc493108d591186e22e384469887c410dd82113c41be0830f1061a208d440b607c990f5a01e9983c97079050f1ba1e2ac3c23077e80ef961d9b83b33876540ec5c1d4bc37a386f3c0db8a1a388326c864200c582184782c3e8538e09b4212b3424030471c08a720f3381e44839cf06dca0d188175f82af4053da0a78c142f825a7049dc085c410ae01f46035e80558c093e810ba0207a040a807fb00fdb01f0803e0406a980c14014ea017cc02960028c00422006f000a20002b), 0, ((Nat.shiftLeft 1 22760) ||| (Nat.shiftLeft 1 28285) ||| (Nat.shiftLeft 1 33821)), 0, 0, (decodePositions 41 0x9c1d11f4a235644227883311046a206ac3df9878ab0df3c18f143173862550c28818164301a05b750b5a41649829a90507809da611c581f5a83dc6073e40e3201a0b0340803e8c078b40ecb01ad6024fe03f0c0517007be00cc0017cc013100176), ((Nat.shiftLeft 1 2604) ||| (Nat.shiftLeft 1 22760)), (decodePositions 11 0x20e14418a06c0c0c1fe16e5c2c3e8491908112100901f8601e2d), 0, 0, 0, 0, 0, 0, (decodePositions 34 0x4e418975c12a282463045e108a7d105421f5643d33078460efa61dc943b370762e0e57a19854316385e460b02e14994283f04acd08d3611a0018a582076024fa03f0c072600de5019fc0320003af0002b), ((Nat.shiftLeft 1 28285)), (decodePositions 15 0x205c83b2d86f900d4441a3482fd585afe090c40de0815018297e052e608ca007e18021b), 0, ((Nat.shiftLeft 1 33821)), (decodePositions 32 0x1380225574473388d59114fa212003eac87a660f1561e1183c10074220dee2191842f230469b08d000fae41c808314b0465608624103b00ff601fb603930070e80de5019fc01cf401310004b), (decodePositions 7 0x2192c4277884e40698208d9011ae0212f), ((Nat.shiftLeft 1 33821) ||| (Nat.shiftLeft 1 40035)), (decodePositions 29 0x9cc912aba2113c41de8835a103861e2ac3b98071390e1961be78330a865350bc8c13b902769848d10765c0aefc10d101f4603b2c049fc064000a5900ebc012740131000c6), 0], [⟨(some 0), 233, 11, true, 165⟩, ⟨(some 1), 15990, 9, true, 165⟩, ⟨(some 2), 33, 0, false, 33⟩, ⟨(some 4), 631, 11, true, 343⟩, ⟨(some 5), 22488, 9, true, 343⟩, ⟨(some 7), 8088, 5, false, 33⟩, ⟨(some 8), 4704, 10, false, 3978⟩, ⟨(some 9), 30366, 2, false, 3378⟩], 0x1c9803602c0c00800606401818000000000000000040c0132700000081800766⟩,
    0⟩
]

theorem mdmlmForCoverRows9_0_checked : mdmlmForCoverRows9_0.all (fun row => row.check mdmlmPhaseLayer8ForCover) = true := by
  decide +kernel

theorem mdmlmForCoverRows9_0_sound : ∀ c, (savedRawMixedLayer mdmlmForCoverRows9_0 c).Sound 9 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer8ForCover_sound mdmlmForCoverRows9_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
