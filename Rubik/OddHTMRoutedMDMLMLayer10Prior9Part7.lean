module

public import Rubik.OddHTMRoutedMDMLMLayer10Prior8
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmForCoverRows9_7 : List RawMixedReplayRow := [
  ⟨⟨1359, 0, []⟩,
    ⟨1359, rawLanesWithFallback 1359 0 #v[((Nat.shiftLeft 1 3076)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36454)), 0, 0, ((Nat.shiftLeft 1 3076) ||| (Nat.shiftLeft 1 38132)), ((Nat.shiftLeft 1 34325)), ((Nat.shiftLeft 1 36454)), ((Nat.shiftLeft 1 167)), ((Nat.shiftLeft 1 2372)), 0, 0, 0, ((Nat.shiftLeft 1 32136)), 0, 0, 0, ((Nat.shiftLeft 1 32136)), 0, ((Nat.shiftLeft 1 36454)), 0], [⟨(some 0), 1067, 0, false, 1067⟩, ⟨(some 3), 4347, 7, false, 3629⟩, ⟨(some 4), 1960, 10, false, 880⟩, ⟨(some 6), 26632, 14, false, 12329⟩, ⟨(some 8), 757, 0, false, 757⟩], 0x800000200000000001000000000080040800010200000010000000000000200⟩,
    0⟩,
  ⟨⟨1363, 0, []⟩,
    ⟨1363, rawLanesWithFallback 1363 0 #v[((Nat.shiftLeft 1 952) ||| (Nat.shiftLeft 1 5848) ||| (Nat.shiftLeft 1 8765)), 0, ((Nat.shiftLeft 1 10276) ||| (Nat.shiftLeft 1 10570) ||| (Nat.shiftLeft 1 30339)), ((Nat.shiftLeft 1 1804)), ((Nat.shiftLeft 1 5955) ||| (Nat.shiftLeft 1 10276)), 0, 0, ((Nat.shiftLeft 1 222)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15763, 2, true, 335⟩, ⟨(some 2), 3756, 3, false, 2275⟩, ⟨(some 4), 1945, 0, false, 1945⟩, ⟨(some 7), 6463, 3, false, 5255⟩, ⟨(some 9), 33097, 3, false, 2595⟩], 0x40000001040100b000408⟩,
    0⟩,
  ⟨⟨1364, 0, []⟩,
    ⟨1364, rawLanesWithFallback 1364 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 783)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5987)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4367, 0, true, 2217⟩, ⟨(some 5), 21531, 10, true, 5337⟩], 0x8000000000000400000000000000000000000⟩,
    0⟩,
  ⟨⟨1374, 0, []⟩,
    ⟨1374, rawLanesWithFallback 1374 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13832)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 726, 9, false, 122⟩], 0x10000000000000000⟩,
    0⟩,
  ⟨⟨1375, 0, []⟩,
    ⟨1375, rawLanesWithFallback 1375 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11144)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1048, 0, false, 1048⟩], 0x4000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1379, 0, []⟩,
    ⟨1379, rawLanesWithFallback 1379 0 #v[0, 0, ((Nat.shiftLeft 1 28879) ||| (Nat.shiftLeft 1 29004)), 0, (decodePositions 4 0x11b721c4b0386786a35), 0, 0, 0, ((Nat.shiftLeft 1 6339)), ((Nat.shiftLeft 1 37317)), 0, ((Nat.shiftLeft 1 6290) ||| (Nat.shiftLeft 1 36359)), 0, 0, ((Nat.shiftLeft 1 6339)), ((Nat.shiftLeft 1 2210) ||| (Nat.shiftLeft 1 7306) ||| (Nat.shiftLeft 1 7425)), 0, 0, (decodePositions 4 0x1263424194385d007b5), 0, 0, 0, 0, ((Nat.shiftLeft 1 2210) ||| (Nat.shiftLeft 1 27189) ||| (Nat.shiftLeft 1 36965))], [⟨(some 2), 3776, 6, false, 878⟩, ⟨(some 3), 4384, 7, true, 1449⟩, ⟨(some 4), 1987, 0, false, 1987⟩, ⟨(some 5), 21599, 9, false, 6401⟩, ⟨(some 7), 6385, 12, true, 3507⟩], 0x50000000000000a00000004004000000020000100080000000014000014000000⟩,
    0⟩,
  ⟨⟨1383, 0, []⟩,
    ⟨1383, rawLanesWithFallback 1383 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 39107)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6098) ||| (Nat.shiftLeft 1 6114) ||| (Nat.shiftLeft 1 37313)), 0, ((Nat.shiftLeft 1 1975)), ((Nat.shiftLeft 1 8691) ||| (Nat.shiftLeft 1 26463) ||| (Nat.shiftLeft 1 37665)), 0, 0, ((Nat.shiftLeft 1 7370)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26929) ||| (Nat.shiftLeft 1 37057) ||| (Nat.shiftLeft 1 37607))], [⟨(some 2), 3790, 10, true, 3507⟩, ⟨(some 3), 4375, 7, true, 2996⟩, ⟨(some 4), 1982, 10, false, 878⟩, ⟨(some 7), 6401, 0, false, 6401⟩], 0x200000000000000000000001000000008020000100000000000002000000000000⟩,
    0⟩,
  ⟨⟨1384, 0, []⟩,
    ⟨1384, rawLanesWithFallback 1384 0 #v[0, ((Nat.shiftLeft 1 37303)), ((Nat.shiftLeft 1 15798)), 0, ((Nat.shiftLeft 1 2340) ||| (Nat.shiftLeft 1 3817)), 0, ((Nat.shiftLeft 1 35833)), 0, 0, ((Nat.shiftLeft 1 4524)), 0, ((Nat.shiftLeft 1 31656)), ((Nat.shiftLeft 1 37303)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6824) ||| (Nat.shiftLeft 1 22004)), ((Nat.shiftLeft 1 1348)), 0, 0, ((Nat.shiftLeft 1 35833)), 0, ((Nat.shiftLeft 1 22004))], [⟨(some 0), 1039, 0, false, 1039⟩, ⟨(some 1), 15784, 11, false, 1048⟩, ⟨(some 3), 4379, 7, false, 1487⟩, ⟨(some 6), 26583, 3, false, 7007⟩, ⟨(some 8), 736, 0, false, 736⟩, ⟨(some 9), 33063, 4, false, 5961⟩], 0x1000010000000000a0200000000000010400000400000008000001000080100000⟩,
    0⟩,
  ⟨⟨1386, 0, []⟩,
    ⟨1386, rawLanesWithFallback 1386 0 #v[0, ((Nat.shiftLeft 1 5887) ||| (Nat.shiftLeft 1 10809) ||| (Nat.shiftLeft 1 16687)), ((Nat.shiftLeft 1 15244) ||| (Nat.shiftLeft 1 15263)), ((Nat.shiftLeft 1 16681) ||| (Nat.shiftLeft 1 16686)), 0, (decodePositions 13 0x901811d701efd032ee86497080f00d8f81a060320c055a606a180611803d3), (decodePositions 5 0x2a3f054780a8e413b8016ff), 0, 0, 0, ((Nat.shiftLeft 1 16681) ||| (Nat.shiftLeft 1 16686)), ((Nat.shiftLeft 1 15263)), 0, 0, ((Nat.shiftLeft 1 16681) ||| (Nat.shiftLeft 1 16686)), 0, 0, ((Nat.shiftLeft 1 5887) ||| (Nat.shiftLeft 1 10809) ||| (Nat.shiftLeft 1 16687)), 0, ((Nat.shiftLeft 1 16681) ||| (Nat.shiftLeft 1 16686)), 0, ((Nat.shiftLeft 1 5887) ||| (Nat.shiftLeft 1 10809)), (decodePositions 18 0x4c4808cc40f7e8197742abb0463d076940a1e41382826e60495c08f200f4a81b58033f6059a80a3d80fcc), 0], [⟨(some 0), 1034, 0, false, 1034⟩, ⟨(some 1), 15786, 5, false, 1034⟩, ⟨(some 2), 3781, 0, true, 2587⟩, ⟨(some 3), 4388, 7, false, 2252⟩, ⟨(some 5), 21580, 5, false, 1978⟩, ⟨(some 6), 26568, 4, false, 2252⟩, ⟨(some 8), 738, 0, false, 738⟩, ⟨(some 9), 33048, 10, false, 17882⟩], 0x1a380100000400001000000008000004000080000000080b2f00000480001000⟩,
    0⟩,
  ⟨⟨1389, 0, []⟩,
    ⟨1389, rawLanesWithFallback 1389 0 #v[0, 0, 0, ((Nat.shiftLeft 1 5914)), 0, ((Nat.shiftLeft 1 5914)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5914)), 0, 0, ((Nat.shiftLeft 1 5914)), 0, 0, 0, ((Nat.shiftLeft 1 5914)), 0, ((Nat.shiftLeft 1 5914)), 0], [⟨(some 4), 1976, 6, false, 1142⟩, ⟨(some 5), 21578, 4, true, 5333⟩], 0x100000200000000002000000020000000000000000000001000004000000000⟩,
    0⟩,
  ⟨⟨1398, 0, []⟩,
    ⟨1398, rawLanesWithFallback 1398 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 130) ||| (Nat.shiftLeft 1 26885)), 0, ((Nat.shiftLeft 1 130) ||| (Nat.shiftLeft 1 23961) ||| (Nat.shiftLeft 1 26885)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12754)), 0, ((Nat.shiftLeft 1 12663)), 0, 0], [⟨(some 4), 1999, 0, false, 1999⟩, ⟨(some 5), 21570, 3, false, 2614⟩, ⟨(some 7), 6436, 8, true, 2126⟩], 0x100002000000000000000000000000000000000001000002000000000000⟩,
    0⟩,
  ⟨⟨1400, 0, []⟩,
    ⟨1400, rawLanesWithFallback 1400 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33970)), 0, ((Nat.shiftLeft 1 33970) ||| (Nat.shiftLeft 1 38073)), ((Nat.shiftLeft 1 9561) ||| (Nat.shiftLeft 1 38073)), 0, ((Nat.shiftLeft 1 33970)), 0, 0, ((Nat.shiftLeft 1 38073)), 0, 0, ((Nat.shiftLeft 1 33970)), 0, ((Nat.shiftLeft 1 8771)), ((Nat.shiftLeft 1 38073)), ((Nat.shiftLeft 1 38073)), 0, 0, 0], [⟨(some 0), 1021, 10, true, 1004⟩, ⟨(some 1), 15800, 11, false, 1414⟩, ⟨(some 3), 4328, 13, false, 61⟩, ⟨(some 6), 26601, 4, false, 7653⟩, ⟨(some 8), 804, 0, true, 756⟩], 0x200480000080000000010000000100001000c0000200000000000000⟩,
    0⟩,
  ⟨⟨1405, 0, []⟩,
    ⟨1405, rawLanesWithFallback 1405 0 #v[0, (decodePositions 4 0xf65c1d890349f009a7), (decodePositions 6 0x4376863230a42e0c81804768036f), 0, ((Nat.shiftLeft 1 25339)), 0, (decodePositions 4 0xf36a1ae000d828019d), 0, 0, (decodePositions 4 0xd31e191980a5280b5b), 0, (decodePositions 5 0x76240c64618bd81cf30091c), ((Nat.shiftLeft 1 6029) ||| (Nat.shiftLeft 1 15671) ||| (Nat.shiftLeft 1 25936)), ((Nat.shiftLeft 1 785)), 0, (decodePositions 5 0x86ed0f4de18bd82ab9009a7), 0, 0, ((Nat.shiftLeft 1 879) ||| (Nat.shiftLeft 1 4942) ||| (Nat.shiftLeft 1 31534)), 0, 0, (decodePositions 5 0x994311eb618c8c27aa01895), 0, ((Nat.shiftLeft 1 5015) ||| (Nat.shiftLeft 1 31534) ||| (Nat.shiftLeft 1 36016))], [⟨(some 0), 1016, 0, false, 1016⟩, ⟨(some 1), 15805, 12, false, 321⟩, ⟨(some 2), 3834, 10, false, 1225⟩, ⟨(some 4), 2010, 3, false, 757⟩, ⟨(some 7), 6446, 0, false, 6446⟩, ⟨(some 8), 801, 0, true, 791⟩, ⟨(some 9), 33084, 12, false, 2816⟩], 0x410002070000018000000060c00004202808003110000010180040000180306000⟩,
    0⟩,
  ⟨⟨1406, 0, []⟩,
    ⟨1406, rawLanesWithFallback 1406 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8617)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 6448, 0, false, 6448⟩], 0x10000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1411, 0, []⟩,
    ⟨1411, rawLanesWithFallback 1411 0 #v[0, 0, 0, ((Nat.shiftLeft 1 6309)), 0, 0, 0, ((Nat.shiftLeft 1 532) ||| (Nat.shiftLeft 1 2291)), ((Nat.shiftLeft 1 532)), 0, 0, 0, 0, ((Nat.shiftLeft 1 772)), 0, 0, ((Nat.shiftLeft 1 532) ||| (Nat.shiftLeft 1 772) ||| (Nat.shiftLeft 1 25896)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3828, 3, true, 1945⟩, ⟨(some 7), 6439, 8, false, 5385⟩], 0x800000004000000000000080100000000020000000000⟩,
    0⟩,
  ⟨⟨1414, 0, []⟩,
    ⟨1414, rawLanesWithFallback 1414 0 #v[((Nat.shiftLeft 1 8829)), 0, 0, 0, 0, ((Nat.shiftLeft 1 30364)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8829) ||| (Nat.shiftLeft 1 30364)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8829)), 0, 0, 0], [⟨(some 2), 3831, 0, true, 2723⟩, ⟨(some 3), 4342, 13, false, 53⟩, ⟨(some 7), 6442, 0, false, 6442⟩], 0x100000000000000000000c000000000000000000000800000000000008⟩,
    0⟩,
  ⟨⟨1422, 0, []⟩,
    ⟨1422, rawLanesWithFallback 1422 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36821)), 0, 0, ((Nat.shiftLeft 1 6562) ||| (Nat.shiftLeft 1 8693) ||| (Nat.shiftLeft 1 28962)), 0, ((Nat.shiftLeft 1 28962) ||| (Nat.shiftLeft 1 34591)), ((Nat.shiftLeft 1 13052) ||| (Nat.shiftLeft 1 34591)), ((Nat.shiftLeft 1 34091)), 0, ((Nat.shiftLeft 1 8693) ||| (Nat.shiftLeft 1 28174) ||| (Nat.shiftLeft 1 30290)), 0, ((Nat.shiftLeft 1 13052)), ((Nat.shiftLeft 1 28962)), 0, 0, 0, 0, 0], [⟨(some 3), 4423, 13, false, 1495⟩, ⟨(some 5), 21522, 3, false, 2663⟩, ⟨(some 6), 26554, 14, false, 2361⟩, ⟨(some 8), 838, 0, true, 754⟩, ⟨(some 9), 33034, 6, false, 6932⟩], 0x10010000002000008010900003400000001000000000000000000⟩,
    0⟩,
  ⟨⟨1427, 0, []⟩,
    ⟨1427, rawLanesWithFallback 1427 0 #v[((Nat.shiftLeft 1 2028) ||| (Nat.shiftLeft 1 3822)), 0, ((Nat.shiftLeft 1 34753)), ((Nat.shiftLeft 1 10241)), 0, ((Nat.shiftLeft 1 17863)), 0, ((Nat.shiftLeft 1 3822)), ((Nat.shiftLeft 1 3822)), ((Nat.shiftLeft 1 26519) ||| (Nat.shiftLeft 1 27218) ||| (Nat.shiftLeft 1 31367)), ((Nat.shiftLeft 1 10241) ||| (Nat.shiftLeft 1 23986)), ((Nat.shiftLeft 1 874)), (decodePositions 5 0x7a870d4a4065ec0558004d2), ((Nat.shiftLeft 1 3822)), ((Nat.shiftLeft 1 3772)), 0, ((Nat.shiftLeft 1 3822)), 0, ((Nat.shiftLeft 1 15612)), ((Nat.shiftLeft 1 1515)), 0, ((Nat.shiftLeft 1 874)), ((Nat.shiftLeft 1 26080)), 0], [⟨(some 0), 999, 0, false, 999⟩, ⟨(some 1), 15827, 11, false, 927⟩, ⟨(some 2), 3800, 6, false, 1838⟩, ⟨(some 3), 4424, 13, false, 1501⟩, ⟨(some 4), 1931, 0, false, 1931⟩, ⟨(some 5), 21527, 9, false, 6095⟩, ⟨(some 8), 835, 0, true, 757⟩, ⟨(some 9), 33031, 7, true, 6211⟩], 0x2200000020010000200001002060280180300040040000100008000100000a⟩,
    0⟩,
  ⟨⟨1429, 0, []⟩,
    ⟨1429, rawLanesWithFallback 1429 0 #v[0, ((Nat.shiftLeft 1 3761)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 940)), ((Nat.shiftLeft 1 3761)), 0, 0, ((Nat.shiftLeft 1 35910)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 992, 9, true, 896⟩, ⟨(some 8), 833, 0, true, 789⟩], 0x400000200400000000000000000000000000100000⟩,
    0⟩,
  ⟨⟨1431, 0, []⟩,
    ⟨1431, rawLanesWithFallback 1431 0 #v[0, ((Nat.shiftLeft 1 934) ||| (Nat.shiftLeft 1 21810)), ((Nat.shiftLeft 1 1039) ||| (Nat.shiftLeft 1 39033)), ((Nat.shiftLeft 1 5236)), (decodePositions 6 0x428487a850cf0c17b002f1200b17), ((Nat.shiftLeft 1 39044)), (decodePositions 6 0x4c43898760f5f41ea14058b80370), ((Nat.shiftLeft 1 5236)), ((Nat.shiftLeft 1 5236)), ((Nat.shiftLeft 1 877)), 0, (decodePositions 7 0x26dc44c4389879130ec0b0b003f2803a8), ((Nat.shiftLeft 1 23117) ||| (Nat.shiftLeft 1 27220)), 0, 0, ((Nat.shiftLeft 1 21644) ||| (Nat.shiftLeft 1 31365)), 0, (decodePositions 5 0x9a3d130ec1ea1403c200370), ((Nat.shiftLeft 1 15332) ||| (Nat.shiftLeft 1 31365)), ((Nat.shiftLeft 1 5236)), ((Nat.shiftLeft 1 5236)), (decodePositions 6 0x4d310799c01da003a300207803a6), ((Nat.shiftLeft 1 5236)), ((Nat.shiftLeft 1 18848) ||| (Nat.shiftLeft 1 24100))], [⟨(some 0), 995, 0, false, 995⟩, ⟨(some 1), 15831, 11, false, 923⟩, ⟨(some 4), 1935, 10, false, 952⟩, ⟨(some 5), 21516, 12, true, 1400⟩, ⟨(some 8), 830, 0, true, 824⟩, ⟨(some 9), 33040, 4, false, 6448⟩], 0x408013020081012020008000000060044c002000400410180260604009003000⟩,
    0⟩,
  ⟨⟨1436, 0, []⟩,
    ⟨1436, rawLanesWithFallback 1436 0 #v[0, ((Nat.shiftLeft 1 17287)), 0, ((Nat.shiftLeft 1 1013) ||| (Nat.shiftLeft 1 2093)), 0, 0, 0, (decodePositions 4 0xdcae05c9c022a803f5), 0, ((Nat.shiftLeft 1 25925)), 0, 0, 0, ((Nat.shiftLeft 1 26045)), 0, 0, ((Nat.shiftLeft 1 26045)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1013) ||| (Nat.shiftLeft 1 11047)), 0], [⟨(some 1), 15836, 11, false, 932⟩, ⟨(some 4), 1940, 0, true, 1820⟩, ⟨(some 5), 21507, 10, false, 9286⟩], 0x100000000000000000400000002000000000020000480000000004000010000⟩,
    0⟩,
  ⟨⟨1437, 0, []⟩,
    ⟨1437, rawLanesWithFallback 1437 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 7282) ||| (Nat.shiftLeft 1 8691) ||| (Nat.shiftLeft 1 10972)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8691) ||| (Nat.shiftLeft 1 28899) ||| (Nat.shiftLeft 1 32212)), 0, 0, 0, ((Nat.shiftLeft 1 26056)), 0, 0, ((Nat.shiftLeft 1 8233) ||| (Nat.shiftLeft 1 8691)), 0, 0, 0, 0, 0], [⟨(some 1), 15837, 11, false, 933⟩, ⟨(some 3), 4432, 7, false, 1457⟩, ⟨(some 8), 824, 0, false, 824⟩, ⟨(some 9), 33027, 7, true, 6448⟩], 0x100000080000000000408000000000000000001400000000000⟩,
    0⟩,
  ⟨⟨1449, 0, []⟩,
    ⟨1449, rawLanesWithFallback 1449 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13945)), 0, 0, ((Nat.shiftLeft 1 31576)), 0, 0, ((Nat.shiftLeft 1 20537) ||| (Nat.shiftLeft 1 28369)), 0, 0, (decodePositions 6 0x3dce065a80a07213594115e80e85), 0, (decodePositions 4 0xd22611ba41c0880eeb), (decodePositions 10 0x37688679d0cb5014c44281c84d650457a08988074280ba2), 0, 0, (decodePositions 4 0xf7d61bb44281c84787), 0, 0], [⟨(some 0), 1452, 0, false, 1452⟩, ⟨(some 1), 16689, 1, false, 5903⟩, ⟨(some 8), 2996, 0, false, 2996⟩, ⟨(some 9), 31929, 5, false, 7408⟩], 0x30300000181903000c0c00000202000002000000008000000000000000000⟩,
    0⟩,
  ⟨⟨1452, 0, []⟩,
    ⟨1452, rawLanesWithFallback 1452 0 #v[((Nat.shiftLeft 1 32454) ||| (Nat.shiftLeft 1 35809)), (decodePositions 17 0x9c53118541d96c373905767099e0119f812ce0211a02b3804448070800c100123e01058012c00002), (decodePositions 18 0x4d1c089e00f9321ce28375e06e280db78127e4233f0259c02970047e0070800d4801a8a02d40047380028), (decodePositions 18 0x4e7109bc81308222f8445db878ed0dc801b84436e886db009dfc096b01258810c901b6c035a4061800511), (decodePositions 18 0x4e2989a3812b481d880373a06e280c68015d9c1d8802952027a804e00091400b910116e00b40012c00002), (decodePositions 24 0x139c4272704c208983411ac622edc4544882ca0f1da1b950372006dd10c510147fc25e1825ac03e280479808d081135021ba04324061800511), (decodePositions 28 0x1392e268e03b890765b0ec401d2f4373a06e720dc501af40326d06340099e00f0c01ad403483061ec0c1181807028a5042340820409ea00e10016a000960001400002), ((Nat.shiftLeft 1 32454) ||| (Nat.shiftLeft 1 37921)), (decodePositions 32 0x139ca272a04dde89b4d11db023004407487ec60dfd01ba9836d8067780c6f218d9431b18589e0afcc15df828ff84efe03b840763809600127e0221003c6406cd80d69017b8027880292804aa), (decodePositions 24 0x139d22725c4d5689700122c622780437e882fa0e1b01bb103722063720c592127e4219903c300590a098b812ce0159c02202043700473808b7), 0, (decodePositions 11 0x26d184da0886fd0ec4010cc81d8802c2c021b802984012c00002), (decodePositions 21 0x9ce71392e26ab44b4a08ac90ee2418e4031b904854078600d6a0187b0267704b38082040ace00cc801820021c0012c00002), 0, (decodePositions 19 0x273944c1a08a1810df61e3b43a0806e400c6ca13dc427b70466a04d9007c500f86011ac018600149400f600090), (decodePositions 8 0xec401d2f43050022c90245000b40012c00002), (decodePositions 5 0x8be11176e1fb1806db00afe), (decodePositions 32 0x139ce2725c4da309b411265422930437e87c990ecb61baf0373906e280dbb018ee031b9060a0099e0127e4219903c30062dc0c3d814900211a02b3804f500914010dc01b5a0239c045b808a9), 0, ((Nat.shiftLeft 1 35767)), ((Nat.shiftLeft 1 35767)), (decodePositions 27 0x26d184da08932a1149822844417d0765b0e8b81cea0373906e280dbb018ee03050055e6099e0127e421990316e052400846809ea010dc01b5a0352005a800028), 0, (decodePositions 22 0x4e74889e00ee241c360376206e890c72018b2424fc84332065840c5b813170259c04592082040ace013d4021b802e440530808e7)], [⟨(some 0), 1449, 0, false, 1449⟩, ⟨(some 2), 1291, 0, false, 1291⟩, ⟨(some 3), 4284, 0, true, 2076⟩, ⟨(some 4), 4555, 10, false, 1291⟩, ⟨(some 5), 21638, 9, false, 1291⟩, ⟨(some 6), 26676, 6, true, 2076⟩, ⟨(some 7), 6542, 6, false, 1291⟩, ⟨(some 8), 2992, 7, false, 1449⟩, ⟨(some 9), 31932, 6, false, 1449⟩], 0xf700033c0080100037c128641920001784900031c7200907e3951f8c90da0fc008⟩,
    0⟩
]

theorem mdmlmForCoverRows9_7_checked : mdmlmForCoverRows9_7.all (fun row => row.check mdmlmPhaseLayer8ForCover) = true := by
  decide +kernel

theorem mdmlmForCoverRows9_7_sound : ∀ c, (savedRawMixedLayer mdmlmForCoverRows9_7 c).Sound 9 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer8ForCover_sound mdmlmForCoverRows9_7_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
