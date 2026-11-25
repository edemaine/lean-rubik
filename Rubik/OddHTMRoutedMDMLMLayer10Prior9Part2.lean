module

public import Rubik.OddHTMRoutedMDMLMLayer10Prior8
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmForCoverRows9_2 : List RawMixedReplayRow := [
  ⟨⟨358, 0, []⟩,
    ⟨358, rawLanesWithFallback 358 0 #v[0, (decodePositions 4 0xf578161941f4b800aa), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20865)), 0, (decodePositions 5 0x9d56138e425b1042de0829e), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20865)), 0, ((Nat.shiftLeft 1 20865)), 0], [⟨(some 0), 629, 0, true, 387⟩, ⟨(some 1), 16198, 14, false, 903⟩, ⟨(some 2), 243, 11, true, 61⟩, ⟨(some 8), 4662, 10, true, 1093⟩, ⟨(some 9), 30358, 7, false, 754⟩], 0x20000080000000000000000000000000003010000100000000000000103000⟩,
    0⟩,
  ⟨⟨384, 0, []⟩,
    ⟨384, rawLanesWithFallback 384 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2767)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 27744, 5, false, 400⟩], 0x800000000000000000000000⟩,
    0⟩,
  ⟨⟨387, 0, []⟩,
    ⟨387, rawLanesWithFallback 387 0 #v[0, 0, ((Nat.shiftLeft 1 31965)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1157)), ((Nat.shiftLeft 1 1995)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 663)), 0, 0], [⟨(some 3), 398, 11, true, 358⟩, ⟨(some 6), 27747, 9, true, 6448⟩, ⟨(some 9), 30657, 11, true, 2577⟩], 0x2000000000000000000000000010100000000000000000000000004000000⟩,
    0⟩,
  ⟨⟨432, 0, []⟩,
    ⟨432, rawLanesWithFallback 432 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 4)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 548, 11, false, 356⟩], 0x2000000000000000000000200000000000⟩,
    0⟩,
  ⟨⟨448, 0, []⟩,
    ⟨448, rawLanesWithFallback 448 0 #v[(decodePositions 14 0x4aae08bc6107101c02428c382221040100630c0b07814490265804c24060300107), (decodePositions 35 0x2454c45c008ac60f7541ec5c3d82078ca0eeee1da683b08875d50dd401b93036de06a470d24e1a3501d710384406f960d9c01b02035b8064060960009d70139b025e003904063d80c3601660028d8010680006), (decodePositions 11 0x259504ad60904c0e9281d24c36de06a4706f3c060bc06fd80221), 0, (decodePositions 4 0xcdde060bc06c380b9a), 0, (decodePositions 7 0x1d2503a0a073780db78143f809fe00c58), 0, 0, (decodePositions 28 0x12f342413045c008ac6108ec208303a71074940e6f01a49c3235854f409dec121a4201103a950747c0df2c17a102bab050b609cf00dbe01a34025ee03160061b00139), 0, (decodePositions 10 0x482608bed0e9281cda037a506a470d24e18bdc08e400a78), (decodePositions 9 0x97d1117da1ba8037260510705b280960009fe00c58), 0, 0, ((Nat.shiftLeft 1 29544) ||| (Nat.shiftLeft 1 38316)), (decodePositions 29 0x9c9412e7023b6044dd885dc10b9a1e3643abc074680df421be5035180666a0c9481461c2751835c4057e0099d0116d81fc003e7806e800c69818c301e2603480062a00b95), (decodePositions 9 0x96d90ea321c3343746061f50ad3e1441c20070182f), (decodePositions 11 0x22fb43a4a073680db781a91c3251061f50801c0afb0142d80221), 0, (decodePositions 10 0x385906fc00dd480eb80126f0222103f8004cb0060300b9e), (decodePositions 10 0x4be88904c0f65e1d204337e0595e0752a0de780c9600d87), 0, (decodePositions 7 0x1ba80374606e4c0db7819bbc12c000b9a)], [⟨(some 0), 535, 11, false, 343⟩, ⟨(some 1), 16288, 10, true, 6814⟩, ⟨(some 2), 467, 11, true, 299⟩, ⟨(some 3), 372, 11, false, 28⟩, ⟨(some 4), 429, 11, false, 165⟩, ⟨(some 5), 22649, 0, true, 6405⟩, ⟨(some 6), 27808, 12, false, 12928⟩, ⟨(some 7), 8249, 2, false, 7169⟩, ⟨(some 8), 4523, 10, true, 2121⟩, ⟨(some 9), 30689, 11, true, 1197⟩], 0x624002a410600051a1370a0100000003a0d0003a70000002a0006400014839160a⟩,
    0⟩,
  ⟨⟨450, 0, []⟩,
    ⟨450, rawLanesWithFallback 450 0 #v[0, ((Nat.shiftLeft 1 30772)), 0, 0, ((Nat.shiftLeft 1 30772)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29881)), 0, ((Nat.shiftLeft 1 29881)), 0, 0, 0, ((Nat.shiftLeft 1 30772)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 530, 4, true, 162⟩], 0x400000000004000010000000000000200000001000⟩,
    0⟩,
  ⟨⟨471, 0, []⟩,
    ⟨471, rawLanesWithFallback 471 0 #v[(decodePositions 6 0x47418850c0cc040edd012aa018c4), (decodePositions 17 0x9afc13506267104c220980711e40224ac25e1840230801a0ff041edc82c730426a06e4c06c10012e), 0, ((Nat.shiftLeft 1 457) ||| (Nat.shiftLeft 1 35440) ||| (Nat.shiftLeft 1 39010)), ((Nat.shiftLeft 1 25778)), 0, ((Nat.shiftLeft 1 4239) ||| (Nat.shiftLeft 1 4893) ||| (Nat.shiftLeft 1 14248)), (decodePositions 9 0x9cf413148224b03e4e04fa801e5c0316c03f180184), (decodePositions 4 0x9f2c128f41c1881543), 0, 0, ((Nat.shiftLeft 1 39463)), 0, (decodePositions 11 0x262903e5087b340f32a1e0b835b5868ac0b42e10090099280dfd), 0, ((Nat.shiftLeft 1 39463)), ((Nat.shiftLeft 1 5722) ||| (Nat.shiftLeft 1 14385)), ((Nat.shiftLeft 1 3458) ||| (Nat.shiftLeft 1 8501)), ((Nat.shiftLeft 1 592)), ((Nat.shiftLeft 1 396) ||| (Nat.shiftLeft 1 585) ||| (Nat.shiftLeft 1 26114)), ((Nat.shiftLeft 1 9318) ||| (Nat.shiftLeft 1 18532) ||| (Nat.shiftLeft 1 35148)), ((Nat.shiftLeft 1 16397) ||| (Nat.shiftLeft 1 35246)), 0, ((Nat.shiftLeft 1 3458) ||| (Nat.shiftLeft 1 8501))], [⟨(some 0), 515, 11, false, 471⟩, ⟨(some 1), 16311, 15, false, 6117⟩, ⟨(some 2), 383, 11, false, 33⟩, ⟨(some 3), 414, 9, false, 150⟩, ⟨(some 4), 439, 0, true, 343⟩, ⟨(some 6), 27831, 12, false, 7911⟩, ⟨(some 8), 4550, 10, false, 1987⟩, ⟨(some 9), 30709, 11, true, 3507⟩], 0xc000180a0c040400301002000105000020000002225040580000440400117018⟩,
    0⟩,
  ⟨⟨476, 0, []⟩,
    ⟨476, rawLanesWithFallback 476 0 #v[0, ((Nat.shiftLeft 1 3435) ||| (Nat.shiftLeft 1 25300)), 0, 0, (decodePositions 4 0x116da1dfac06c280d6b), 0, ((Nat.shiftLeft 1 25300) ||| (Nat.shiftLeft 1 25728)), ((Nat.shiftLeft 1 36049)), ((Nat.shiftLeft 1 25201) ||| (Nat.shiftLeft 1 26501)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3435) ||| (Nat.shiftLeft 1 12093) ||| (Nat.shiftLeft 1 30699)), 0, 0, 0, 0, ((Nat.shiftLeft 1 25201)), ((Nat.shiftLeft 1 39905)), ((Nat.shiftLeft 1 2881)), 0], [⟨(some 0), 504, 12, false, 25⟩, ⟨(some 1), 16316, 15, false, 9655⟩, ⟨(some 2), 370, 11, false, 38⟩, ⟨(some 3), 421, 11, false, 149⟩, ⟨(some 4), 450, 0, false, 450⟩, ⟨(some 6), 27836, 15, false, 6422⟩, ⟨(some 7), 8277, 14, false, 6239⟩, ⟨(some 8), 4545, 0, true, 2015⟩], 0x2040002000000000006000000000000000000006040200000080000000c000⟩,
    0⟩,
  ⟨⟨583, 0, []⟩,
    ⟨583, rawLanesWithFallback 583 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 341)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 341)), 0], [⟨(some 9), 30825, 11, true, 2073⟩], 0x1000000000000000000000000000000000000004000000000000000000000000⟩,
    0⟩,
  ⟨⟨672, 0, []⟩,
    ⟨672, rawLanesWithFallback 672 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38176)), 0, 0, ((Nat.shiftLeft 1 38176)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38176)), ((Nat.shiftLeft 1 982) ||| (Nat.shiftLeft 1 15327) ||| (Nat.shiftLeft 1 16973)), 0, 0, 0], [⟨(some 1), 16512, 3, false, 308⟩, ⟨(some 2), 217, 0, false, 217⟩, ⟨(some 3), 0, 0, false, 0⟩, ⟨(some 8), 4994, 4, false, 308⟩], 0x2040100000000000000000000000000000100000000400000000000000⟩,
    0⟩,
  ⟨⟨727, 0, []⟩,
    ⟨727, rawLanesWithFallback 727 0 #v[0, 0, ((Nat.shiftLeft 1 4197) ||| (Nat.shiftLeft 1 7013) ||| (Nat.shiftLeft 1 35144)), (decodePositions 4 0xcce20fe50082e80242), (decodePositions 5 0x9861097be0d92c0db280c1a), 0, ((Nat.shiftLeft 1 18839)), 0, ((Nat.shiftLeft 1 6785)), (decodePositions 5 0x8e820f84c12f7c09c080c1a), ((Nat.shiftLeft 1 6921) ||| (Nat.shiftLeft 1 13908) ||| (Nat.shiftLeft 1 33311)), ((Nat.shiftLeft 1 37597)), (decodePositions 4 0x1129012f7c1b2581b65), ((Nat.shiftLeft 1 1024)), ((Nat.shiftLeft 1 6921) ||| (Nat.shiftLeft 1 13908)), ((Nat.shiftLeft 1 11376)), 0, ((Nat.shiftLeft 1 36498) ||| (Nat.shiftLeft 1 37597)), ((Nat.shiftLeft 1 3098) ||| (Nat.shiftLeft 1 7013)), (decodePositions 4 0x10418199c41fca0105d), 0, ((Nat.shiftLeft 1 18839)), ((Nat.shiftLeft 1 15469)), (decodePositions 5 0x7e850f84c1881025ef81381)], [⟨(some 0), 736, 0, false, 736⟩, ⟨(some 1), 15127, 11, false, 727⟩, ⟨(some 2), 4158, 0, true, 918⟩, ⟨(some 3), 4999, 0, true, 1303⟩, ⟨(some 6), 26167, 1, true, 1303⟩, ⟨(some 8), 1375, 0, false, 1375⟩, ⟨(some 9), 32647, 1, false, 1375⟩], 0x9208000800040d0420800000880900410801808480100000100049040d06000000⟩,
    0⟩,
  ⟨⟨731, 0, []⟩,
    ⟨731, rawLanesWithFallback 731 0 #v[0, (decodePositions 4 0x10eaa1c9c02dbf05383), ((Nat.shiftLeft 1 27600)), ((Nat.shiftLeft 1 1394)), ((Nat.shiftLeft 1 35176)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1296) ||| (Nat.shiftLeft 1 23422) ||| (Nat.shiftLeft 1 34645)), 0, 0, ((Nat.shiftLeft 1 29296)), 0, 0, ((Nat.shiftLeft 1 2503)), 0, ((Nat.shiftLeft 1 21276)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17625) ||| (Nat.shiftLeft 1 36580))], [⟨(some 0), 735, 0, true, 731⟩, ⟨(some 8), 1379, 0, false, 1379⟩, ⟨(some 9), 32651, 1, false, 1379⟩], 0x400000000000000020000040000000200000003000000000000040000480301000⟩,
    0⟩,
  ⟨⟨736, 0, []⟩,
    ⟨736, rawLanesWithFallback 736 0 #v[0, 0, ((Nat.shiftLeft 1 24752) ||| (Nat.shiftLeft 1 35865) ||| (Nat.shiftLeft 1 35879)), (decodePositions 7 0x23a1440b203d5002b8a04e3802a680485), (decodePositions 6 0x498408c711125e219c03ce4026d0), (decodePositions 5 0x9512059a20267802ad80548), ((Nat.shiftLeft 1 35865) ||| (Nat.shiftLeft 1 35879)), 0, 0, (decodePositions 7 0x23a244613879c80d7ca18804085881052), ((Nat.shiftLeft 1 15524) ||| (Nat.shiftLeft 1 37207)), (decodePositions 5 0x8e8c0720604e5c026180484), ((Nat.shiftLeft 1 9936) ||| (Nat.shiftLeft 1 14595) ||| (Nat.shiftLeft 1 35953)), (decodePositions 4 0x59a20415402a400460), ((Nat.shiftLeft 1 27428) ||| (Nat.shiftLeft 1 37449) ||| (Nat.shiftLeft 1 40180)), (decodePositions 4 0x11d1820b7c39a980484), 0, 0, ((Nat.shiftLeft 1 24752) ||| (Nat.shiftLeft 1 35865) ||| (Nat.shiftLeft 1 35879)), (decodePositions 5 0x8e8507aa004e38082a80548), 0, ((Nat.shiftLeft 1 35865)), (decodePositions 4 0xd64816c7419a281ae1), (decodePositions 5 0x8e8c0f3901387c085881052)], [⟨(some 0), 727, 0, false, 727⟩, ⟨(some 1), 15136, 11, false, 736⟩, ⟨(some 2), 4173, 0, true, 905⟩, ⟨(some 3), 5008, 0, true, 1120⟩, ⟨(some 6), 26176, 1, true, 1120⟩, ⟨(some 8), 1384, 0, false, 1384⟩, ⟨(some 9), 32656, 1, false, 1384⟩], 0x124a000800080c8100000041401b410904348124200000001309098c0c81000000⟩,
    0⟩,
  ⟨⟨737, 0, []⟩,
    ⟨737, rawLanesWithFallback 737 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 720)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21823)), 0, 0, 0], [⟨(some 4), 1676, 0, true, 1004⟩, ⟨(some 7), 6136, 1, true, 880⟩], 0x200000000000000000000100000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨738, 0, []⟩,
    ⟨738, rawLanesWithFallback 738 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 173) ||| (Nat.shiftLeft 1 12963) ||| (Nat.shiftLeft 1 20019)), 0, 0, ((Nat.shiftLeft 1 173) ||| (Nat.shiftLeft 1 3342)), 0, 0, 0, ((Nat.shiftLeft 1 16542)), ((Nat.shiftLeft 1 12963) ||| (Nat.shiftLeft 1 36922)), ((Nat.shiftLeft 1 1593) ||| (Nat.shiftLeft 1 5027) ||| (Nat.shiftLeft 1 20805)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28140)), 0, 0, 0, ((Nat.shiftLeft 1 16542))], [⟨(some 0), 722, 4, false, 288⟩, ⟨(some 1), 15138, 2, false, 288⟩, ⟨(some 3), 5010, 10, false, 1050⟩, ⟨(some 4), 1669, 0, true, 1291⟩, ⟨(some 5), 21142, 1, true, 1291⟩, ⟨(some 6), 26178, 14, false, 1050⟩, ⟨(some 8), 1386, 0, false, 1386⟩], 0x100000000000080000000000081860010000000000120000001800000000000000⟩,
    0⟩,
  ⟨⟨747, 0, []⟩,
    ⟨747, rawLanesWithFallback 747 0 #v[0, ((Nat.shiftLeft 1 28763)), 0, ((Nat.shiftLeft 1 795)), ((Nat.shiftLeft 1 15215) ||| (Nat.shiftLeft 1 25877) ||| (Nat.shiftLeft 1 34608)), ((Nat.shiftLeft 1 17475)), 0, ((Nat.shiftLeft 1 17475)), ((Nat.shiftLeft 1 17475)), ((Nat.shiftLeft 1 15215)), (decodePositions 6 0x4718084830cfe019f8c2221816df), (decodePositions 4 0x10e6019fbc018d00304), (decodePositions 4 0x119ec19fbc16378032a), ((Nat.shiftLeft 1 17475) ||| (Nat.shiftLeft 1 36452)), 0, ((Nat.shiftLeft 1 38933)), (decodePositions 5 0x8e630f2a219f8c222183b62), (decodePositions 6 0x4cbd087300e16e19fbc33c30031a), 0, 0, ((Nat.shiftLeft 1 15202) ||| (Nat.shiftLeft 1 17475)), (decodePositions 5 0x873810e6019fbc328a8031a), ((Nat.shiftLeft 1 17475)), ((Nat.shiftLeft 1 810))], [⟨(some 0), 835, 0, true, 757⟩, ⟨(some 1), 15147, 11, false, 1099⟩, ⟨(some 2), 4120, 10, false, 1048⟩, ⟨(some 3), 4959, 0, true, 1259⟩, ⟨(some 4), 1606, 0, true, 1138⟩, ⟨(some 5), 21177, 9, true, 6117⟩, ⟨(some 7), 6177, 0, false, 6177⟩, ⟨(some 8), 1353, 0, false, 1353⟩], 0x40010150040000003404404000082048480098010040080000202204000008000⟩,
    0⟩,
  ⟨⟨754, 0, []⟩,
    ⟨754, rawLanesWithFallback 754 0 #v[0, ((Nat.shiftLeft 1 813) ||| (Nat.shiftLeft 1 35214)), 0, ((Nat.shiftLeft 1 10638)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 813) ||| (Nat.shiftLeft 1 3654)), 0, ((Nat.shiftLeft 1 10638)), ((Nat.shiftLeft 1 813) ||| (Nat.shiftLeft 1 15198) ||| (Nat.shiftLeft 1 31269)), 0, ((Nat.shiftLeft 1 27442)), ((Nat.shiftLeft 1 15198) ||| (Nat.shiftLeft 1 27442)), 0, 0, ((Nat.shiftLeft 1 25875)), 0, ((Nat.shiftLeft 1 15198) ||| (Nat.shiftLeft 1 34618))], [⟨(some 0), 830, 0, true, 824⟩, ⟨(some 2), 4111, 0, true, 1375⟩, ⟨(some 4), 1592, 9, true, 878⟩, ⟨(some 5), 21172, 5, true, 1987⟩, ⟨(some 8), 1348, 0, false, 1348⟩], 0x84000010000008090000041408000020000000000000000000000004000021000⟩,
    0⟩,
  ⟨⟨756, 0, []⟩,
    ⟨756, rawLanesWithFallback 756 0 #v[0, 0, ((Nat.shiftLeft 1 30242)), 0, 0, 0, ((Nat.shiftLeft 1 15390) ||| (Nat.shiftLeft 1 30242)), 0, ((Nat.shiftLeft 1 35886)), 0, 0, 0, ((Nat.shiftLeft 1 30242)), 0, ((Nat.shiftLeft 1 488) ||| (Nat.shiftLeft 1 36075)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15156, 12, false, 38⟩, ⟨(some 4), 1585, 0, true, 985⟩, ⟨(some 5), 21182, 6, false, 899⟩, ⟨(some 8), 1358, 0, false, 1358⟩, ⟨(some 9), 32676, 3, true, 2231⟩], 0x180000020000000000040001100000000008000000⟩,
    0⟩,
  ⟨⟨757, 0, []⟩,
    ⟨757, rawLanesWithFallback 757 0 #v[0, ((Nat.shiftLeft 1 30790)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15222) ||| (Nat.shiftLeft 1 20794)), 0, ((Nat.shiftLeft 1 20794)), ((Nat.shiftLeft 1 70) ||| (Nat.shiftLeft 1 30790)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 824, 0, false, 824⟩, ⟨(some 2), 4123, 3, false, 1405⟩, ⟨(some 3), 4945, 12, false, 1225⟩, ⟨(some 4), 1584, 9, true, 38⟩], 0x8040000090000000000000000000004000⟩,
    0⟩,
  ⟨⟨767, 0, []⟩,
    ⟨767, rawLanesWithFallback 767 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16790)), ((Nat.shiftLeft 1 12009) ||| (Nat.shiftLeft 1 15151)), 0, 0, 0, 0, ((Nat.shiftLeft 1 364) ||| (Nat.shiftLeft 1 2410)), ((Nat.shiftLeft 1 15707)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15151))], [⟨(some 1), 15167, 11, false, 1089⟩, ⟨(some 8), 1363, 0, false, 1363⟩], 0x8000000000008010000000000000204008000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨780, 0, []⟩,
    ⟨780, rawLanesWithFallback 780 0 #v[0, (decodePositions 7 0x23b343e5d867060c40212da82533048db), (decodePositions 4 0xf8c6153e0269784b6a), 0, ((Nat.shiftLeft 1 19759) ||| (Nat.shiftLeft 1 36946)), 0, ((Nat.shiftLeft 1 21763) ||| (Nat.shiftLeft 1 26374) ||| (Nat.shiftLeft 1 36946)), 0, 0, ((Nat.shiftLeft 1 40063)), 0, (decodePositions 12 0x121ce2414847ad88f3611d9a23a042f6384b6a050d406e140487806b7), (decodePositions 5 0x905211d9a188042f6385503), 0, 0, (decodePositions 4 0xce0c188042697806b7), 0, (decodePositions 5 0x9b96121ce17b1c25b5048db), 0, 0, 0, (decodePositions 4 0x120a423cd82a818286a), 0, ((Nat.shiftLeft 1 1719) ||| (Nat.shiftLeft 1 35237) ||| (Nat.shiftLeft 1 40063))], [⟨(some 2), 4149, 0, true, 1193⟩, ⟨(some 3), 4976, 0, true, 1358⟩, ⟨(some 4), 1619, 0, true, 999⟩, ⟨(some 6), 26220, 6, true, 1358⟩, ⟨(some 7), 6158, 6, true, 1193⟩, ⟨(some 8), 1332, 15, false, 964⟩, ⟨(some 9), 32700, 6, true, 791⟩], 0x2000035000000000104000a1000000700670000080000018000030000182304000⟩,
    0⟩,
  ⟨⟨791, 0, []⟩,
    ⟨791, rawLanesWithFallback 791 0 #v[((Nat.shiftLeft 1 3674) ||| (Nat.shiftLeft 1 14631)), ((Nat.shiftLeft 1 1418)), (decodePositions 10 0x32bd84b680931e121cc167680ff700b14010ec01e180338), (decodePositions 6 0x3efb836340345401e6c01b6800ea), (decodePositions 5 0x457f078d20742003c180338), 0, (decodePositions 4 0xca9012d7824c7803b7), 0, 0, ((Nat.shiftLeft 1 25255)), (decodePositions 10 0x3efb87677099ae10c201b210220b0346803968007500076), (decodePositions 6 0x315383dd707aec0b3b402c5004b7), 0, 0, ((Nat.shiftLeft 1 4932) ||| (Nat.shiftLeft 1 14243) ||| (Nat.shiftLeft 1 18738)), (decodePositions 8 0xc54e160a4276f84b68096bc1250c01e180338), 0, (decodePositions 6 0x32a40545809286124a8234b8058a), 0, 0, 0, 0, (decodePositions 4 0xb77e12d440ded01a34), ((Nat.shiftLeft 1 824))], [⟨(some 0), 796, 10, false, 316⟩, ⟨(some 1), 15191, 11, false, 969⟩, ⟨(some 2), 4134, 6, false, 1230⟩, ⟨(some 4), 1623, 0, true, 1427⟩, ⟨(some 5), 21163, 3, false, 933⟩, ⟨(some 7), 6163, 0, false, 6163⟩, ⟨(some 8), 1343, 0, false, 1343⟩, ⟨(some 9), 32711, 8, false, 19367⟩], 0x81c000000000000302000c9840000000c198281000000081800120c018a900408⟩,
    0⟩,
  ⟨⟨815, 0, []⟩,
    ⟨815, rawLanesWithFallback 815 0 #v[0, ((Nat.shiftLeft 1 830)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31033)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25286)), ((Nat.shiftLeft 1 783)), 0, 0, 0, ((Nat.shiftLeft 1 7351))], [⟨(some 2), 4199, 0, true, 1353⟩, ⟨(some 6), 26255, 6, false, 7389⟩, ⟨(some 8), 1414, 0, false, 1414⟩, ⟨(some 9), 32735, 15, true, 9657⟩], 0x100000000008000200000000000000080000000000000000000000000000100000⟩,
    0⟩,
  ⟨⟨824, 0, []⟩,
    ⟨824, rawLanesWithFallback 824 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1263)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30367)), ((Nat.shiftLeft 1 11231) ||| (Nat.shiftLeft 1 15153) ||| (Nat.shiftLeft 1 23495)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14349) ||| (Nat.shiftLeft 1 34355))], [⟨(some 0), 757, 0, false, 757⟩, ⟨(some 1), 15224, 13, true, 1099⟩, ⟨(some 6), 26264, 6, false, 5337⟩, ⟨(some 8), 1437, 0, false, 1437⟩, ⟨(some 9), 32744, 15, true, 5385⟩], 0x100000000000000030000400000000000000000000000000000100000000000000⟩,
    0⟩
]

theorem mdmlmForCoverRows9_2_checked : mdmlmForCoverRows9_2.all (fun row => row.check mdmlmPhaseLayer8ForCover) = true := by
  decide +kernel

theorem mdmlmForCoverRows9_2_sound : ∀ c, (savedRawMixedLayer mdmlmForCoverRows9_2 c).Sound 9 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer8ForCover_sound mdmlmForCoverRows9_2_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
