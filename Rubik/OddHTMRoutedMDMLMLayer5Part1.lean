module

public import Rubik.OddHTMRoutedMDMLMLayer4
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows5_1 : List RawMixedReplayRow := [
  ⟨⟨1111, 0, []⟩,
    ⟨1111, rawLanesWithFallback 1111 0 #v[0, 0, (decodePositions 4 0x59aa015c802a880481), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1397)), 0, ((Nat.shiftLeft 1 1397)), 0, 0, ((Nat.shiftLeft 1 7067)), ((Nat.shiftLeft 1 7067)), (decodePositions 4 0x7ab606e600db981aaa), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1312, 0, false, 1312⟩, ⟨(some 1), 15511, 11, false, 1111⟩, ⟨(some 2), 3996, 9, false, 2604⟩, ⟨(some 3), 4724, 10, false, 2587⟩, ⟨(some 4), 1828, 0, false, 1828⟩, ⟨(some 6), 26329, 4, true, 1978⟩, ⟨(some 8), 883, 0, false, 883⟩, ⟨(some 9), 32809, 1, false, 9294⟩], 0xc0c02008000000080000800000000000000181800000⟩,
    0⟩,
  ⟨⟨1120, 0, []⟩,
    ⟨1120, rawLanesWithFallback 1120 0 #v[0, 0, 0, 0, (decodePositions 4 0x11ac621f6c099200574), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x13ab4261241d1481b9a)], [⟨(some 3), 4704, 10, false, 3978⟩, ⟨(some 6), 26345, 1, false, 11733⟩], 0x100000000000000000000000000000000000000000000000000001000000000000⟩,
    0⟩,
  ⟨⟨1138, 0, []⟩,
    ⟨1138, rawLanesWithFallback 1138 0 #v[0, ((Nat.shiftLeft 1 1177) ||| (Nat.shiftLeft 1 1385)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23805) ||| (Nat.shiftLeft 1 32478)), ((Nat.shiftLeft 1 1373) ||| (Nat.shiftLeft 1 23792)), ((Nat.shiftLeft 1 23792)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1373)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4789, 10, false, 1891⟩, ⟨(some 4), 1820, 0, false, 1820⟩, ⟨(some 6), 26308, 14, false, 1891⟩, ⟨(some 8), 946, 0, false, 946⟩, ⟨(some 9), 32788, 12, false, 12866⟩], 0x40000000000000100418000000000000300000⟩,
    0⟩,
  ⟨⟨1182, 0, []⟩,
    ⟨1182, rawLanesWithFallback 1182 0 #v[0, 0, (decodePositions 4 0x1302603908027e804f6), 0, 0, 0, (decodePositions 4 0x13026088a8110800e42), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1886, 0, false, 1886⟩, ⟨(some 5), 20976, 3, false, 3378⟩], 0x1000000000008000000⟩,
    0⟩,
  ⟨⟨1193, 0, []⟩,
    ⟨1193, rawLanesWithFallback 1193 0 #v[0, (decodePositions 4 0x157401f800212803ad), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x1237223f60055d007e0), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3978, 0, false, 3978⟩, ⟨(some 7), 6113, 0, false, 6113⟩], 0x20000000000000000000000000000000000000004000⟩,
    0⟩,
  ⟨⟨1197, 0, []⟩,
    ⟨1197, rawLanesWithFallback 1197 0 #v[((Nat.shiftLeft 1 1276) ||| (Nat.shiftLeft 1 26506)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26506)), 0, ((Nat.shiftLeft 1 1276) ||| (Nat.shiftLeft 1 26506)), 0, 0, ((Nat.shiftLeft 1 26506)), 0, 0, 0, 0], [⟨(some 2), 3971, 10, false, 1138⟩, ⟨(some 3), 4740, 10, false, 1820⟩, ⟨(some 4), 1891, 0, false, 1891⟩, ⟨(some 5), 20996, 10, false, 8929⟩], 0x100000001000008000000000000000000000000000000000000040⟩,
    0⟩,
  ⟨⟨1225, 0, []⟩,
    ⟨1225, rawLanesWithFallback 1225 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 1419) ||| (Nat.shiftLeft 1 25877)), 0, ((Nat.shiftLeft 1 15826) ||| (Nat.shiftLeft 1 25877)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1197, 0, false, 1197⟩, ⟨(some 1), 15625, 2, true, 343⟩], 0x100000600000000000⟩,
    0⟩,
  ⟨⟨1245, 0, []⟩,
    ⟨1245, rawLanesWithFallback 1245 0 #v[0, ((Nat.shiftLeft 1 915) ||| (Nat.shiftLeft 1 2840)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2840) ||| (Nat.shiftLeft 1 15322))], [⟨(some 0), 1177, 10, true, 343⟩, ⟨(some 1), 15645, 11, false, 1197⟩], 0xc000000000000000000000000000000000000000000000000000000000001000⟩,
    0⟩,
  ⟨⟨1259, 0, []⟩,
    ⟨1259, rawLanesWithFallback 1259 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1276)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1276) ||| (Nat.shiftLeft 1 24442)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24442)), 0], [⟨(some 3), 4500, 10, true, 1820⟩, ⟨(some 6), 26458, 7, false, 9286⟩], 0x200000000000000001000000000000000000000000000000800000000000000⟩,
    0⟩,
  ⟨⟨1291, 0, []⟩,
    ⟨1291, rawLanesWithFallback 1291 0 #v[0, (decodePositions 4 0xa24013d40240803ff), 0, ((Nat.shiftLeft 1 1251)), 0, ((Nat.shiftLeft 1 1251)), (decodePositions 4 0x7b760f6441e5103c66), ((Nat.shiftLeft 1 1251) ||| (Nat.shiftLeft 1 15754)), ((Nat.shiftLeft 1 15754)), 0, ((Nat.shiftLeft 1 15754)), 0, 0, ((Nat.shiftLeft 1 1251)), ((Nat.shiftLeft 1 15754)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1251)), 0, 0, ((Nat.shiftLeft 1 15754)), 0], [⟨none, 1291, 0, false, 1291⟩, ⟨(some 0), 1131, 4, true, 299⟩, ⟨(some 1), 15691, 2, true, 299⟩, ⟨(some 3), 4555, 10, false, 1291⟩, ⟨(some 6), 26442, 6, false, 9294⟩, ⟨(some 8), 1312, 0, false, 1312⟩, ⟨(some 9), 32922, 3, false, 1312⟩], 0x2000000000400000000000004400000000100001000d8100800000200301000⟩,
    0⟩,
  ⟨⟨1303, 0, []⟩,
    ⟨1303, rawLanesWithFallback 1303 0 #v[0, 0, 0, 0, (decodePositions 4 0x131461e72c085a00514), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x10ea2219e81be881bfa)], [⟨(some 3), 4446, 10, false, 3378⟩, ⟨(some 6), 26505, 4, false, 7907⟩], 0x100000000000000000000000000000000000000000000000000001000000000000⟩,
    0⟩,
  ⟨⟨1312, 0, []⟩,
    ⟨1312, rawLanesWithFallback 1312 0 #v[0, 0, (decodePositions 4 0x58ea01448027080431), ((Nat.shiftLeft 1 7163)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1301)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7163)), 0, (decodePositions 4 0x7b7606fe00de501b13), 0, 0, 0, ((Nat.shiftLeft 1 1301)), 0, 0, 0, 0], [⟨(some 0), 1111, 0, false, 1111⟩, ⟨(some 1), 15712, 11, false, 1312⟩, ⟨(some 2), 4216, 15, false, 1828⟩, ⟨(some 3), 4461, 10, true, 1978⟩, ⟨(some 4), 1528, 0, false, 1528⟩, ⟨(some 6), 26500, 4, false, 2587⟩, ⟨(some 8), 1291, 0, false, 1291⟩, ⟨(some 9), 32980, 6, true, 5854⟩], 0x1000000000c0c00008000000000000800000000000004181800000⟩,
    0⟩,
  ⟨⟨1355, 0, []⟩,
    ⟨1355, rawLanesWithFallback 1355 0 #v[((Nat.shiftLeft 1 916) ||| (Nat.shiftLeft 1 32624)), 0, 0, 0, 0, ((Nat.shiftLeft 1 916)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32624)), 0], [⟨(some 3), 4354, 7, true, 33⟩, ⟨(some 6), 26623, 8, true, 7397⟩], 0x200000000000000000000000000000000000000000000000800000000000010⟩,
    0⟩,
  ⟨⟨1386, 0, []⟩,
    ⟨1386, rawLanesWithFallback 1386 0 #v[0, ((Nat.shiftLeft 1 841) ||| (Nat.shiftLeft 1 857)), (decodePositions 4 0x555a00d6401a4802d5), 0, 0, (decodePositions 16 0x7cde0f9701dc682abf055580a8d401af0035b006ac00d5401a90034b005ce00b5000478007c), ((Nat.shiftLeft 1 6486) ||| (Nat.shiftLeft 1 6501)), 0, ((Nat.shiftLeft 1 845) ||| (Nat.shiftLeft 1 6488)), 0, 0, (decodePositions 4 0x555a00d6401a4802d5), 0, ((Nat.shiftLeft 1 845) ||| (Nat.shiftLeft 1 6488)), 0, (decodePositions 4 0x7630067400cb281956), 0, ((Nat.shiftLeft 1 841) ||| (Nat.shiftLeft 1 857)), (decodePositions 4 0x7630067400cb281956), 0, 0, ((Nat.shiftLeft 1 6486) ||| (Nat.shiftLeft 1 6501)), (decodePositions 17 0x3b90076380ec6416c202d8105470067500ce881966032c6065780cae8195a032b00654c09de013b9), 0], [⟨none, 1386, 0, false, 1386⟩, ⟨(some 0), 1034, 0, false, 1034⟩, ⟨(some 1), 15786, 5, false, 1034⟩, ⟨(some 3), 4388, 7, false, 2252⟩, ⟨(some 6), 26568, 4, false, 2252⟩, ⟨(some 8), 738, 0, false, 738⟩, ⟨(some 9), 33048, 10, false, 17882⟩], 0x1a1f0000000181b00000c0c00048000c0c000000900018030b00000181b00000⟩,
    0⟩,
  ⟨⟨1436, 0, []⟩,
    ⟨1436, rawLanesWithFallback 1436 0 #v[0, 0, 0, ((Nat.shiftLeft 1 1373)), 0, 0, 0, ((Nat.shiftLeft 1 1373) ||| (Nat.shiftLeft 1 26075)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1373)), 0], [⟨(some 4), 1940, 0, true, 1820⟩, ⟨(some 5), 21507, 10, false, 9286⟩], 0x100000000000000000000000000000000000000000400000000004000000000⟩,
    0⟩,
  ⟨⟨1452, 0, []⟩,
    ⟨1452, rawLanesWithFallback 1452 0 #v[0, 0, 0, ((Nat.shiftLeft 1 3360) ||| (Nat.shiftLeft 1 35304)), 0, ((Nat.shiftLeft 1 3360) ||| (Nat.shiftLeft 1 35304)), 0, 0, ((Nat.shiftLeft 1 3360) ||| (Nat.shiftLeft 1 35304)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3360) ||| (Nat.shiftLeft 1 35304)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 1291, 0, false, 1291⟩, ⟨(some 4), 4555, 10, false, 1291⟩, ⟨(some 5), 21638, 9, false, 1291⟩, ⟨(some 7), 6542, 6, false, 1291⟩], 0x12000000000000001200000009000009000000000⟩,
    0⟩,
  ⟨⟨1495, 0, []⟩,
    ⟨1495, rawLanesWithFallback 1495 0 #v[0, 0, (decodePositions 4 0x70220396406fd80dc4), 0, (decodePositions 4 0x702208c88111980e59), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1528, 0, false, 1528⟩, ⟨(some 1), 16735, 9, false, 5217⟩, ⟨(some 8), 2903, 13, true, 33⟩, ⟨(some 9), 31975, 5, false, 9286⟩], 0x20600181800000⟩,
    0⟩,
  ⟨⟨1509, 0, []⟩,
    ⟨1509, rawLanesWithFallback 1509 0 #v[0, 0, 0, ((Nat.shiftLeft 1 23845)), 0, ((Nat.shiftLeft 1 3411)), 0, ((Nat.shiftLeft 1 3411) ||| (Nat.shiftLeft 1 23845)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3411) ||| (Nat.shiftLeft 1 23845)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4500, 10, true, 1820⟩, ⟨(some 5), 21620, 13, true, 1820⟩], 0x2000000000000000000000000800001000008000000000⟩,
    0⟩,
  ⟨⟨1528, 0, []⟩,
    ⟨1528, rawLanesWithFallback 1528 0 #v[0, 0, 0, ((Nat.shiftLeft 1 9444)), 0, ((Nat.shiftLeft 1 3436)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3436)), 0, 0, ((Nat.shiftLeft 1 9444)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3436)), 0, 0, ((Nat.shiftLeft 1 9444)), 0], [⟨none, 1528, 0, false, 1528⟩, ⟨(some 2), 1312, 0, false, 1312⟩, ⟨(some 3), 4216, 15, false, 1828⟩, ⟨(some 4), 4461, 10, true, 1978⟩, ⟨(some 5), 21677, 13, true, 1978⟩], 0x20000000200000000000000010000000100000000000000080000200000000⟩,
    0⟩,
  ⟨⟨1547, 0, []⟩,
    ⟨1547, rawLanesWithFallback 1547 0 #v[0, 0, 0, ((Nat.shiftLeft 1 32515)), 0, ((Nat.shiftLeft 1 3461)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4523, 10, true, 2121⟩, ⟨(some 5), 21719, 13, true, 2121⟩], 0x1000008000000000⟩,
    0⟩,
  ⟨⟨1820, 0, []⟩,
    ⟨1820, rawLanesWithFallback 1820 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24147)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24147)), 0], [⟨(some 2), 1138, 0, false, 1138⟩, ⟨(some 4), 4789, 10, false, 1891⟩], 0x20000000000000000000000000000000000000200000000000000000000000⟩,
    0⟩,
  ⟨⟨1828, 0, []⟩,
    ⟨1828, rawLanesWithFallback 1828 0 #v[0, 0, 0, ((Nat.shiftLeft 1 9928)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9928)), ((Nat.shiftLeft 1 9928)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9928)), 0], [⟨(some 2), 1111, 0, false, 1111⟩, ⟨(some 3), 3996, 9, false, 2604⟩, ⟨(some 4), 4724, 10, false, 2587⟩, ⟨(some 5), 21772, 5, true, 1978⟩], 0x20000000000000000000004010000000000000000000000000008000000000⟩,
    0⟩,
  ⟨⟨1886, 0, []⟩,
    ⟨1886, rawLanesWithFallback 1886 0 #v[0, 0, ((Nat.shiftLeft 1 3374) ||| (Nat.shiftLeft 1 3410) ||| (Nat.shiftLeft 1 14042)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x911008e0011b10212b), 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 1886, 0, false, 1886⟩, ⟨(some 0), 1978, 0, false, 1978⟩, ⟨(some 1), 16998, 9, true, 2587⟩, ⟨(some 8), 3094, 0, false, 3094⟩, ⟨(some 9), 32124, 9, false, 1891⟩], 0xc0c00000000000000000000000000000000000400000⟩,
    0⟩,
  ⟨⟨1891, 0, []⟩,
    ⟨1891, rawLanesWithFallback 1891 0 #v[0, 0, 0, (decodePositions 8 0xd0b60dcbc1b6d834b20248603f3807bd00d2f), 0, 0, 0, ((Nat.shiftLeft 1 3411) ||| (Nat.shiftLeft 1 18569)), 0, 0, ((Nat.shiftLeft 1 18569)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3411) ||| (Nat.shiftLeft 1 18569)), 0, 0, ((Nat.shiftLeft 1 18569)), 0, 0, 0, 0], [⟨(some 0), 1971, 4, true, 165⟩, ⟨(some 1), 17013, 11, false, 6405⟩, ⟨(some 3), 3971, 10, false, 1138⟩, ⟨(some 4), 4740, 10, false, 1820⟩, ⟨(some 8), 3080, 9, false, 1886⟩, ⟨(some 9), 32135, 3, false, 6113⟩], 0x2000000020000000000000000100000000c00000000c0c00000000⟩,
    0⟩,
  ⟨⟨1951, 0, []⟩,
    ⟨1951, rawLanesWithFallback 1951 0 #v[((Nat.shiftLeft 1 3557) ||| (Nat.shiftLeft 1 33117)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3557)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3557)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4354, 7, true, 33⟩, ⟨(some 5), 22135, 14, true, 7397⟩], 0x100000000000001000000000000020⟩,
    0⟩,
  ⟨⟨1978, 0, []⟩,
    ⟨1978, rawLanesWithFallback 1978 0 #v[0, 0, 0, ((Nat.shiftLeft 1 9837)), 0, (decodePositions 17 0x97af12f38231741d06039ad06a7e04930091d00fc301eaa0377806e680daf01abc02bcc014f8028c), 0, ((Nat.shiftLeft 1 3533) ||| (Nat.shiftLeft 1 9837)), ((Nat.shiftLeft 1 9837)), 0, ((Nat.shiftLeft 1 3533)), 0, 0, ((Nat.shiftLeft 1 9837)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 1978, 0, false, 1978⟩, ⟨(some 0), 1886, 0, false, 1886⟩, ⟨(some 1), 17105, 11, false, 6113⟩, ⟨(some 4), 4388, 7, false, 2252⟩, ⟨(some 5), 22084, 4, false, 5176⟩, ⟨(some 8), 3378, 0, false, 3378⟩, ⟨(some 9), 32219, 2, false, 11733⟩], 0x10000000100000200800031380008000000000⟩,
    0⟩,
  ⟨⟨1987, 0, []⟩,
    ⟨1987, rawLanesWithFallback 1987 0 #v[0, ((Nat.shiftLeft 1 2877) ||| (Nat.shiftLeft 1 3433)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17914) ||| (Nat.shiftLeft 1 18538)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1875, 10, false, 471⟩, ⟨(some 1), 17109, 11, false, 6117⟩], 0x200000000000000000000000000000000000000000001000⟩,
    0⟩,
  ⟨⟨2039, 0, []⟩,
    ⟨2039, rawLanesWithFallback 2039 0 #v[0, 0, (decodePositions 4 0x6f68040ec064a80ba1), 0, 0, 0, 0, 0, 0, (decodePositions 4 0x91c6081ac064a80ba1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1828, 0, false, 1828⟩, ⟨(some 1), 17150, 11, false, 6346⟩, ⟨(some 8), 3431, 0, true, 2121⟩, ⟨(some 9), 32276, 6, true, 6814⟩], 0x2030000000000000000181800000⟩,
    0⟩,
  ⟨⟨2076, 0, []⟩,
    ⟨2076, rawLanesWithFallback 2076 0 #v[0, 0, 0, ((Nat.shiftLeft 1 3076)), 0, ((Nat.shiftLeft 1 3076)), 0, 0, ((Nat.shiftLeft 1 35548)), 0, ((Nat.shiftLeft 1 3076)), 0, 0, ((Nat.shiftLeft 1 3076)), ((Nat.shiftLeft 1 35548)), 0, 0, 0, 0, ((Nat.shiftLeft 1 35548)), 0, 0, ((Nat.shiftLeft 1 35548)), 0], [⟨(some 2), 883, 0, false, 883⟩, ⟨(some 4), 4837, 10, false, 883⟩, ⟨(some 5), 22260, 2, true, 5854⟩, ⟨(some 7), 7094, 8, true, 5854⟩], 0x400000000800000000000002080000000100000200000001000001000000000⟩,
    0⟩,
  ⟨⟨2121, 0, []⟩,
    ⟨2121, rawLanesWithFallback 2121 0 #v[((Nat.shiftLeft 1 3005) ||| (Nat.shiftLeft 1 32848)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3005) ||| (Nat.shiftLeft 1 32848)), ((Nat.shiftLeft 1 32848)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32848)), 0], [⟨(some 2), 946, 0, false, 946⟩, ⟨(some 3), 3609, 13, false, 33⟩, ⟨(some 4), 4882, 10, false, 3094⟩, ⟨(some 5), 22287, 10, false, 7911⟩], 0x20000000000000000000000000000000000000200800000000000000000010⟩,
    0⟩,
  ⟨⟨2158, 0, []⟩,
    ⟨2158, rawLanesWithFallback 2158 0 #v[0, 0, (decodePositions 4 0x6c3a03ae4067a00c11), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x8d4808f6010fb01f4d), 0, 0, 0, 0, 0], [⟨(some 0), 1709, 10, true, 1312⟩, ⟨(some 1), 17182, 14, true, 1312⟩, ⟨(some 8), 3310, 0, true, 946⟩, ⟨(some 9), 32308, 12, true, 12866⟩], 0x18180000000000000000000000000000000000000000181800000⟩,
    0⟩,
  ⟨⟨2232, 0, []⟩,
    ⟨2232, rawLanesWithFallback 2232 0 #v[0, 0, (decodePositions 24 0x135782293036de062ec076200b4181680827670493807bf00ace014ac0280804f5008ae00bbc00b4e00b4001160010c0018800250000900002), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5896) ||| (Nat.shiftLeft 1 16696)), 0, 0, 0, (decodePositions 4 0x827005c200a1e81439), 0, 0, (decodePositions 7 0x104e0155c019d802e10050f40a1b81433), 0, 0, 0, 0, 0], [⟨(some 0), 4388, 7, false, 2252⟩, ⟨(some 1), 17592, 6, false, 2252⟩, ⟨(some 2), 2736, 10, false, 2281⟩, ⟨(some 3), 2760, 0, false, 2760⟩, ⟨(some 4), 2281, 0, false, 2281⟩, ⟨(some 5), 23112, 6, false, 2281⟩, ⟨(some 7), 5118, 9, false, 2281⟩, ⟨(some 8), 2252, 0, false, 2252⟩, ⟨(some 9), 31272, 3, false, 2252⟩], 0x5800000c0c0000000000c00000000000000000000005f800000⟩,
    0⟩
]

theorem mdmlmPhaseRows5_1_checked : mdmlmPhaseRows5_1.all (fun row => row.check mdmlmPhaseLayer4) = true := by
  decide +kernel

theorem mdmlmPhaseRows5_1_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows5_1 c).Sound 5 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer4_sound mdmlmPhaseRows5_1_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
