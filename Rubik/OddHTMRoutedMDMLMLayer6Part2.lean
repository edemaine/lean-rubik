module

public import Rubik.OddHTMRoutedMDMLMLayer5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows6_2 : List RawMixedReplayRow := [
  ⟨⟨1167, 0, []⟩,
    ⟨1167, rawLanesWithFallback 1167 0 #v[0, 0, ((Nat.shiftLeft 1 1419) ||| (Nat.shiftLeft 1 29498)), 0, 0, 0, ((Nat.shiftLeft 1 15682) ||| (Nat.shiftLeft 1 29498)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15682) ||| (Nat.shiftLeft 1 25065)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1419) ||| (Nat.shiftLeft 1 25065)), 0, 0], [⟨(some 0), 1259, 0, false, 1259⟩, ⟨(some 1), 15567, 11, false, 1355⟩], 0x10000000000000000c00000000000000000000000100000000001800000⟩,
    0⟩,
  ⟨⟨1182, 0, []⟩,
    ⟨1182, rawLanesWithFallback 1182 0 #v[0, (decodePositions 4 0xcf1606354027e804f6), ((Nat.shiftLeft 1 1277) ||| (Nat.shiftLeft 1 3650) ||| (Nat.shiftLeft 1 38931)), 0, 0, 0, ((Nat.shiftLeft 1 3650) ||| (Nat.shiftLeft 1 38931)), 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xcf16088a81108018d5), 0, (decodePositions 4 0xcf1606354027e804f6), (decodePositions 4 0xcf16088a81108018d5), 0, 0, 0, 0, 0], [⟨none, 1182, 0, false, 1182⟩, ⟨(some 2), 3975, 10, false, 2638⟩, ⟨(some 3), 4751, 0, true, 2361⟩, ⟨(some 4), 1886, 0, false, 1886⟩, ⟨(some 5), 20976, 3, false, 3378⟩], 0x200800004000000000000000000000000040000000000420000⟩,
    0⟩,
  ⟨⟨1193, 0, []⟩,
    ⟨1193, rawLanesWithFallback 1193 0 #v[0, ((Nat.shiftLeft 1 2746)), (decodePositions 4 0x13264237fc0212803ad), 0, 0, 0, (decodePositions 4 0x13264246e447ec08dff), 0, 0, 0, 0, (decodePositions 4 0x13264237fc0212803ad), 0, 0, 0, ((Nat.shiftLeft 1 2746)), 0, 0, 0, 0, 0, (decodePositions 4 0x13264246e447ec08dff), 0, 0], [⟨none, 1193, 0, false, 1193⟩, ⟨(some 2), 3978, 0, false, 3978⟩, ⟨(some 3), 4737, 0, true, 3767⟩, ⟨(some 4), 1882, 10, false, 1120⟩, ⟨(some 7), 6113, 0, false, 6113⟩], 0x100000000000000000200000000020000000000000200000000040000800⟩,
    0⟩,
  ⟨⟨1197, 0, []⟩,
    ⟨1197, rawLanesWithFallback 1197 0 #v[((Nat.shiftLeft 1 26506)), 0, 0, (decodePositions 10 0x4c170981211d9a192c81aa000e5f01c8601a5c027b80474), ((Nat.shiftLeft 1 1272) ||| (Nat.shiftLeft 1 6316)), 0, 0, (decodePositions 16 0x1305c26048387a870b90d2e019e28325903d4106a800aa0411158221101cbe0390c034b804fc), ((Nat.shiftLeft 1 26506)), 0, ((Nat.shiftLeft 1 1276) ||| (Nat.shiftLeft 1 26506)), 0, (decodePositions 4 0x11d8419e440c56004f8), 0, ((Nat.shiftLeft 1 26506)), 0, ((Nat.shiftLeft 1 26506)), 0, 0, ((Nat.shiftLeft 1 26506)), 0, 0, ((Nat.shiftLeft 1 1276)), 0], [⟨none, 1197, 0, false, 1197⟩, ⟨(some 0), 1225, 0, false, 1225⟩, ⟨(some 2), 3971, 10, false, 1138⟩, ⟨(some 4), 1891, 0, false, 1891⟩, ⟨(some 5), 20996, 10, false, 8929⟩, ⟨(some 7), 6117, 0, false, 6117⟩, ⟨(some 8), 848, 0, false, 848⟩], 0x1000000000200000001000004001080000a0000400c40000000844400000001⟩,
    0⟩,
  ⟨⟨1225, 0, []⟩,
    ⟨1225, rawLanesWithFallback 1225 0 #v[0, ((Nat.shiftLeft 1 1419) ||| (Nat.shiftLeft 1 26601)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15826) ||| (Nat.shiftLeft 1 26601)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1419) ||| (Nat.shiftLeft 1 26601)), 0, ((Nat.shiftLeft 1 15826) ||| (Nat.shiftLeft 1 26601))], [⟨(some 0), 1197, 0, false, 1197⟩, ⟨(some 1), 15625, 2, true, 343⟩], 0xc000010000000000000000000000006000000000000000000000000000001000⟩,
    0⟩,
  ⟨⟨1230, 0, []⟩,
    ⟨1230, rawLanesWithFallback 1230 0 #v[(decodePositions 12 0x10ff221a30430907ce80ee301aad4058c8084100a560102801e700392), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 12 0x10ff21f9a83e7407c130ee301aad41e2d03bdb03824069ac058c80841), 0], [⟨(some 0), 1193, 0, false, 1193⟩, ⟨(some 1), 15630, 11, false, 1182⟩, ⟨(some 8), 1225, 0, false, 1225⟩, ⟨(some 9), 32960, 6, true, 1245⟩], 0x1818000000000000000000000000000000000000000000000000000000000606⟩,
    0⟩,
  ⟨⟨1241, 0, []⟩,
    ⟨1241, rawLanesWithFallback 1241 0 #v[0, 0, 0, 0, 0, (decodePositions 12 0x10e68194501d7183a9a0540c04804088a80b1600b140159c018d8030e), 0, (decodePositions 12 0x10e68194501ee983da30540c093ec127081a1a0341604804088a80b16), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1182, 0, false, 1182⟩, ⟨(some 1), 15641, 11, false, 1193⟩, ⟨(some 8), 1245, 0, false, 1245⟩, ⟨(some 9), 32957, 1, false, 7136⟩], 0xc0c0030300000000000000⟩,
    0⟩,
  ⟨⟨1245, 0, []⟩,
    ⟨1245, rawLanesWithFallback 1245 0 #v[0, ((Nat.shiftLeft 1 2840)), 0, 0, ((Nat.shiftLeft 1 915) ||| (Nat.shiftLeft 1 17956)), 0, ((Nat.shiftLeft 1 15322) ||| (Nat.shiftLeft 1 17956)), 0, 0, ((Nat.shiftLeft 1 915) ||| (Nat.shiftLeft 1 17956)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15322) ||| (Nat.shiftLeft 1 17956)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2840) ||| (Nat.shiftLeft 1 15322))], [⟨none, 1245, 0, false, 1245⟩, ⟨(some 0), 1177, 10, true, 343⟩, ⟨(some 1), 15645, 11, false, 1197⟩], 0x2000000000000000200000000000000000000030000000100000600000000800⟩,
    0⟩,
  ⟨⟨1259, 0, []⟩,
    ⟨1259, rawLanesWithFallback 1259 0 #v[((Nat.shiftLeft 1 1276) ||| (Nat.shiftLeft 1 24442)), ((Nat.shiftLeft 1 1000) ||| (Nat.shiftLeft 1 1272)), 0, ((Nat.shiftLeft 1 24442)), (decodePositions 4 0x1021617a48027c003e8), 0, ((Nat.shiftLeft 1 24210) ||| (Nat.shiftLeft 1 33035)), ((Nat.shiftLeft 1 1276) ||| (Nat.shiftLeft 1 24442)), ((Nat.shiftLeft 1 1276) ||| (Nat.shiftLeft 1 24442)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1276) ||| (Nat.shiftLeft 1 24442)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1276)), 0, 0, 0, 0], [⟨(some 2), 4267, 10, false, 1436⟩, ⟨(some 3), 4500, 10, true, 1820⟩, ⟨(some 4), 1509, 0, false, 1509⟩, ⟨(some 6), 26458, 7, false, 9286⟩, ⟨(some 8), 1208, 6, false, 182⟩, ⟨(some 9), 32938, 7, true, 5849⟩], 0x100000000000000048000000000000900418000060004000300080⟩,
    0⟩,
  ⟨⟨1262, 0, []⟩,
    ⟨1262, rawLanesWithFallback 1262 0 #v[0, 0, (decodePositions 8 0x13146195201211822b603040042d001d500375), 0, (decodePositions 4 0x131460908c115b010b4), 0, (decodePositions 4 0x131460908c115b010b4), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1495, 0, false, 1495⟩, ⟨(some 5), 21432, 6, false, 1495⟩], 0x1000002000018000000⟩,
    0⟩,
  ⟨⟨1263, 0, []⟩,
    ⟨1263, rawLanesWithFallback 1263 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 1277) ||| (Nat.shiftLeft 1 9292)), 0, ((Nat.shiftLeft 1 9292) ||| (Nat.shiftLeft 1 9464)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1277) ||| (Nat.shiftLeft 1 24443)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9464) ||| (Nat.shiftLeft 1 24443))], [⟨(some 3), 4511, 0, true, 2721⟩, ⟨(some 6), 26451, 4, false, 2721⟩], 0x100000000000000000800000000000000000000000000002000001000000000000⟩,
    0⟩,
  ⟨⟨1279, 0, []⟩,
    ⟨1279, rawLanesWithFallback 1279 0 #v[0, 0, ((Nat.shiftLeft 1 1372) ||| (Nat.shiftLeft 1 4252)), 0, (decodePositions 4 0xf6c60df44084e0055c), 0, ((Nat.shiftLeft 1 4252) ||| (Nat.shiftLeft 1 14289)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1372) ||| (Nat.shiftLeft 1 14289))], [⟨(some 4), 1446, 7, false, 108⟩, ⟨(some 5), 21397, 12, true, 2721⟩], 0x80000000000000000000000000000000000000000000001000002000008000000⟩,
    0⟩,
  ⟨⟨1291, 0, []⟩,
    ⟨1291, rawLanesWithFallback 1291 0 #v[((Nat.shiftLeft 1 1251) ||| (Nat.shiftLeft 1 15754)), ((Nat.shiftLeft 1 1153) ||| (Nat.shiftLeft 1 1298)), (decodePositions 4 0x7b760f1980240803ff), (decodePositions 12 0xe4c60f628163902c41056be06d8402a180515009c60124c0217003fd), (decodePositions 4 0x58860624c03d8804e1), ((Nat.shiftLeft 1 1251) ||| (Nat.shiftLeft 1 15754)), ((Nat.shiftLeft 1 15761)), ((Nat.shiftLeft 1 1251) ||| (Nat.shiftLeft 1 15754)), ((Nat.shiftLeft 1 1251) ||| (Nat.shiftLeft 1 15754)), (decodePositions 4 0x58860624c03d8804e1), ((Nat.shiftLeft 1 1251) ||| (Nat.shiftLeft 1 15754)), (decodePositions 4 0x7b220f2880289004f5), (decodePositions 4 0x86540f61814eb01bca), ((Nat.shiftLeft 1 1251) ||| (Nat.shiftLeft 1 15754)), (decodePositions 12 0xbf840f6e01ec503d2a079a60f2981e3702ca6037f606f180d71004e3), 0, ((Nat.shiftLeft 1 1251) ||| (Nat.shiftLeft 1 15754)), (decodePositions 4 0x7b760f6441e5103c66), 0, ((Nat.shiftLeft 1 1251) ||| (Nat.shiftLeft 1 15754)), 0, (decodePositions 4 0xa24013d40240803ff), ((Nat.shiftLeft 1 1251) ||| (Nat.shiftLeft 1 15754)), (decodePositions 4 0x86540f61814eb01bca)], [⟨none, 1291, 0, false, 1291⟩, ⟨(some 0), 1131, 4, true, 299⟩, ⟨(some 1), 15691, 2, true, 299⟩, ⟨(some 2), 4284, 0, true, 2076⟩, ⟨(some 3), 4555, 10, false, 1291⟩, ⟨(some 4), 1452, 0, false, 1452⟩, ⟨(some 6), 26442, 6, false, 9294⟩, ⟨(some 8), 1312, 0, false, 1312⟩, ⟨(some 9), 32922, 3, false, 1312⟩], 0x100027010000220030201000189c04810c0c0444002100200410810c4f81800806⟩,
    0⟩,
  ⟨⟨1303, 0, []⟩,
    ⟨1303, rawLanesWithFallback 1303 0 #v[0, 0, (decodePositions 4 0x131460df440dfd010b4), (decodePositions 12 0x1338626290496f87c230f3981c508163a02464021660144c027000430), ((Nat.shiftLeft 1 4276) ||| (Nat.shiftLeft 1 31179)), 0, 0, 0, 0, (decodePositions 4 0x131461e72c085a00514), 0, 0, (decodePositions 4 0x10ea2219e81be881bfa), 0, (decodePositions 12 0x1126221d48433c881bc0f0d417efc25f083dba06fa406fe40de581b12), 0, 0, 0, (decodePositions 4 0x10ea2219e83ce580514), 0, 0, 0, 0, ((Nat.shiftLeft 1 7162) ||| (Nat.shiftLeft 1 14289) ||| (Nat.shiftLeft 1 34641))], [⟨none, 1303, 0, false, 1303⟩, ⟨(some 0), 1120, 0, false, 1120⟩, ⟨(some 1), 15703, 11, false, 1303⟩, ⟨(some 2), 4207, 15, false, 1182⟩, ⟨(some 3), 4446, 10, false, 3378⟩, ⟨(some 4), 1519, 13, true, 1495⟩, ⟨(some 6), 26505, 4, false, 7907⟩, ⟨(some 8), 1286, 9, false, 878⟩, ⟨(some 9), 32985, 15, false, 6401⟩], 0x20000000000002000000001818000100000004000000000000001c0c08000000⟩,
    0⟩,
  ⟨⟨1312, 0, []⟩,
    ⟨1312, rawLanesWithFallback 1312 0 #v[((Nat.shiftLeft 1 1301) ||| (Nat.shiftLeft 1 7163)), ((Nat.shiftLeft 1 1073) ||| (Nat.shiftLeft 1 1249)), ((Nat.shiftLeft 1 1073) ||| (Nat.shiftLeft 1 11381)), 0, 0, (decodePositions 26 0x4c5108c750f39413868201b8402407fde0feb01eaa82c720587e0aff0085a8058600a9c013cc026e0049800906011980215003fd0056e00a900107801cc), ((Nat.shiftLeft 1 6931) ||| (Nat.shiftLeft 1 7114)), 0, ((Nat.shiftLeft 1 7163)), (decodePositions 4 0x7b7606c4c028900431), ((Nat.shiftLeft 1 1301)), (decodePositions 4 0x58ea01448027080431), 0, ((Nat.shiftLeft 1 1301)), ((Nat.shiftLeft 1 7163)), ((Nat.shiftLeft 1 7114)), ((Nat.shiftLeft 1 1301) ||| (Nat.shiftLeft 1 7163)), ((Nat.shiftLeft 1 1073) ||| (Nat.shiftLeft 1 1249)), (decodePositions 4 0x7b7606fe00de501b13), 0, 0, ((Nat.shiftLeft 1 6931) ||| (Nat.shiftLeft 1 7114)), (decodePositions 26 0x47e00875010cf60f6e01ed403c4f06fa00beb017d482f9405c820b36c136d81be4037a206e880dba81b01035c406a980d4881a7f02c900580c0afd014ef), (decodePositions 4 0x58ea06fe00de5004e1)], [⟨none, 1312, 0, false, 1312⟩, ⟨(some 0), 1111, 0, false, 1111⟩, ⟨(some 1), 15712, 11, false, 1312⟩, ⟨(some 2), 4216, 15, false, 1828⟩, ⟨(some 3), 4461, 10, true, 1978⟩, ⟨(some 4), 1528, 0, false, 1528⟩, ⟨(some 6), 26500, 4, false, 2587⟩, ⟨(some 8), 1291, 0, false, 1291⟩, ⟨(some 9), 32980, 6, true, 5854⟩], 0x40da1b0000000181b0001000202040000c0c082030100018030b00000000700080⟩,
    0⟩,
  ⟨⟨1343, 0, []⟩,
    ⟨1343, rawLanesWithFallback 1343 0 #v[0, 0, (decodePositions 4 0x13382041440296803d3), 0, 0, 0, (decodePositions 4 0x1338208a80112d01051), 0, 0, (decodePositions 4 0xcb8605aec0296803d3), 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x13382041440296803d3), 0, 0, 0, 0, 0], [⟨(some 4), 2039, 0, false, 2039⟩, ⟨(some 5), 21481, 1, true, 1182⟩], 0x1000000000000000000000000100000001000000000008000000⟩,
    0⟩,
  ⟨⟨1353, 0, []⟩,
    ⟨1353, rawLanesWithFallback 1353 0 #v[0, 0, ((Nat.shiftLeft 1 904) ||| (Nat.shiftLeft 1 912)), 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xf44a19f9801c800388), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26598) ||| (Nat.shiftLeft 1 31269)), 0, 0, 0, 0, 0], [⟨(some 8), 747, 0, false, 747⟩, ⟨(some 9), 33104, 15, true, 7659⟩], 0x18000000000000000600000000000000000000000000180000000⟩,
    0⟩,
  ⟨⟨1355, 0, []⟩,
    ⟨1355, rawLanesWithFallback 1355 0 #v[0, ((Nat.shiftLeft 1 880) ||| (Nat.shiftLeft 1 912)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23982) ||| (Nat.shiftLeft 1 32589)), 0, ((Nat.shiftLeft 1 916) ||| (Nat.shiftLeft 1 32624)), 0, ((Nat.shiftLeft 1 916)), 0, (decodePositions 4 0xfe9a176b801c800370), ((Nat.shiftLeft 1 916) ||| (Nat.shiftLeft 1 32624)), ((Nat.shiftLeft 1 32624)), 0, ((Nat.shiftLeft 1 916) ||| (Nat.shiftLeft 1 32624)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3752, 9, false, 3446⟩, ⟨(some 3), 4354, 7, true, 33⟩, ⟨(some 4), 1951, 0, false, 1951⟩, ⟨(some 6), 26623, 8, true, 7397⟩, ⟨(some 8), 749, 0, true, 747⟩, ⟨(some 9), 33103, 12, false, 7659⟩], 0x8000002048600000080000900018000000000000300000⟩,
    0⟩,
  ⟨⟨1358, 0, []⟩,
    ⟨1358, rawLanesWithFallback 1358 0 #v[0, (decodePositions 4 0x121601c3401d08031d), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x122b623e4c04858070d), 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x133a22456c47c988ce1)], [⟨(some 2), 3767, 0, false, 3767⟩, ⟨(some 7), 6472, 11, true, 6040⟩], 0x200000000000000000000001000000000000000000000000000000000000004000⟩,
    0⟩,
  ⟨⟨1359, 0, []⟩,
    ⟨1359, rawLanesWithFallback 1359 0 #v[0, ((Nat.shiftLeft 1 917) ||| (Nat.shiftLeft 1 32625)), 0, 0, ((Nat.shiftLeft 1 917) ||| (Nat.shiftLeft 1 32138)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32138) ||| (Nat.shiftLeft 1 36824)), 0, ((Nat.shiftLeft 1 32625) ||| (Nat.shiftLeft 1 36824))], [⟨(some 3), 4347, 7, false, 3629⟩, ⟨(some 6), 26632, 14, false, 12329⟩], 0x100000400000000000000000000000000000000000000000000001000000008000⟩,
    0⟩,
  ⟨⟨1375, 0, []⟩,
    ⟨1375, rawLanesWithFallback 1375 0 #v[0, 0, ((Nat.shiftLeft 1 1156) ||| (Nat.shiftLeft 1 28997)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1156) ||| (Nat.shiftLeft 1 28997)), 0, 0, 0, ((Nat.shiftLeft 1 15465) ||| (Nat.shiftLeft 1 24752)), 0, 0, ((Nat.shiftLeft 1 15465) ||| (Nat.shiftLeft 1 24752)), 0, 0, 0, 0, 0], [⟨(some 0), 1048, 0, false, 1048⟩, ⟨(some 1), 15775, 11, false, 1039⟩], 0x180000000c0000000000c000000000000000000000001800000⟩,
    0⟩,
  ⟨⟨1379, 0, []⟩,
    ⟨1379, rawLanesWithFallback 1379 0 #v[0, ((Nat.shiftLeft 1 1299) ||| (Nat.shiftLeft 1 2384)), ((Nat.shiftLeft 1 1299) ||| (Nat.shiftLeft 1 2384)), 0, 0, 0, ((Nat.shiftLeft 1 2384) ||| (Nat.shiftLeft 1 27508)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26481) ||| (Nat.shiftLeft 1 27508)), 0, 0, 0, ((Nat.shiftLeft 1 2384) ||| (Nat.shiftLeft 1 27508)), 0, ((Nat.shiftLeft 1 26481) ||| (Nat.shiftLeft 1 27508)), ((Nat.shiftLeft 1 1299) ||| (Nat.shiftLeft 1 26481)), 0, 0, ((Nat.shiftLeft 1 1299) ||| (Nat.shiftLeft 1 26481)), 0, 0], [⟨(some 2), 3776, 6, false, 878⟩, ⟨(some 4), 1987, 0, false, 1987⟩, ⟨(some 5), 21599, 9, false, 6401⟩, ⟨(some 7), 6385, 12, true, 3507⟩], 0x800000001001000008000000000010000000000004000000000002010000⟩,
    0⟩,
  ⟨⟨1383, 0, []⟩,
    ⟨1383, rawLanesWithFallback 1383 0 #v[0, ((Nat.shiftLeft 1 1011) ||| (Nat.shiftLeft 1 3773)), ((Nat.shiftLeft 1 1011) ||| (Nat.shiftLeft 1 3773)), 0, 0, 0, ((Nat.shiftLeft 1 3773) ||| (Nat.shiftLeft 1 39081)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36268) ||| (Nat.shiftLeft 1 39081)), 0, 0, 0, ((Nat.shiftLeft 1 3773) ||| (Nat.shiftLeft 1 39081)), 0, ((Nat.shiftLeft 1 36268) ||| (Nat.shiftLeft 1 39081)), ((Nat.shiftLeft 1 1011) ||| (Nat.shiftLeft 1 36268)), 0, 0, ((Nat.shiftLeft 1 1011) ||| (Nat.shiftLeft 1 36268)), 0, 0], [⟨(some 2), 3790, 10, true, 3507⟩, ⟨(some 4), 1982, 10, false, 878⟩, ⟨(some 5), 21588, 3, false, 1987⟩, ⟨(some 7), 6401, 0, false, 6401⟩], 0x200000004000400020000000000040000000000001000000000008004000⟩,
    0⟩,
  ⟨⟨1384, 0, []⟩,
    ⟨1384, rawLanesWithFallback 1384 0 #v[0, 0, ((Nat.shiftLeft 1 1252) ||| (Nat.shiftLeft 1 33293)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1252) ||| (Nat.shiftLeft 1 33293)), 0, 0, 0, ((Nat.shiftLeft 1 15753) ||| (Nat.shiftLeft 1 38144)), 0, 0, ((Nat.shiftLeft 1 15753) ||| (Nat.shiftLeft 1 38144)), 0, 0, 0, 0, 0], [⟨(some 0), 1039, 0, false, 1039⟩, ⟨(some 1), 15784, 11, false, 1048⟩], 0x180000000c0000000000c000000000000000000000001800000⟩,
    0⟩,
  ⟨⟨1386, 0, []⟩,
    ⟨1386, rawLanesWithFallback 1386 0 #v[((Nat.shiftLeft 1 845) ||| (Nat.shiftLeft 1 6488)), 0, ((Nat.shiftLeft 1 725) ||| (Nat.shiftLeft 1 10925)), ((Nat.shiftLeft 1 6488)), 0, (decodePositions 22 0x47d088f7011a5e1a1c43408065cf07cde0a8d407a700ee701cb0029b8048b8088800f0001a400300005d000a1e00fbc01df8038f), 0, ((Nat.shiftLeft 1 845) ||| (Nat.shiftLeft 1 6488)), ((Nat.shiftLeft 1 6488)), 0, ((Nat.shiftLeft 1 845)), ((Nat.shiftLeft 1 725) ||| (Nat.shiftLeft 1 10925)), 0, ((Nat.shiftLeft 1 6488)), ((Nat.shiftLeft 1 6488)), ((Nat.shiftLeft 1 15128)), 0, 0, ((Nat.shiftLeft 1 15128)), ((Nat.shiftLeft 1 845)), 0, 0, (decodePositions 23 0x23f6447d088f700d0e21a124340803b9005b02088440e2081b3903492066e40cc48195801e9c0396005370088800f0001a400300005d0), 0], [⟨none, 1386, 0, false, 1386⟩, ⟨(some 2), 3781, 0, true, 2587⟩, ⟨(some 4), 1978, 0, false, 1978⟩, ⟨(some 5), 21580, 5, false, 1978⟩, ⟨(some 7), 6390, 5, true, 2587⟩], 0x504000000100040000000202000800002080000010400001480004000400008⟩,
    0⟩,
  ⟨⟨1405, 0, []⟩,
    ⟨1405, rawLanesWithFallback 1405 0 #v[0, ((Nat.shiftLeft 1 773) ||| (Nat.shiftLeft 1 2290)), 0, 0, ((Nat.shiftLeft 1 1156) ||| (Nat.shiftLeft 1 25325)), 0, ((Nat.shiftLeft 1 15370) ||| (Nat.shiftLeft 1 25325)), 0, 0, 0, 0, ((Nat.shiftLeft 1 25325) ||| (Nat.shiftLeft 1 26171)), ((Nat.shiftLeft 1 2290) ||| (Nat.shiftLeft 1 25492)), 0, 0, ((Nat.shiftLeft 1 2290) ||| (Nat.shiftLeft 1 23795)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1016, 0, false, 1016⟩, ⟨(some 1), 15805, 12, false, 321⟩, ⟨(some 2), 3834, 10, false, 1225⟩, ⟨(some 7), 6446, 0, false, 6446⟩], 0x2000000000800c000000000000100000600000004000⟩,
    0⟩,
  ⟨⟨1422, 0, []⟩,
    ⟨1422, rawLanesWithFallback 1422 0 #v[0, 0, (decodePositions 4 0x10f322132c3d820037d), 0, (decodePositions 4 0x130261ec1007210037d), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x130260ddb80cb800e42), 0, 0, 0, 0, (decodePositions 4 0x10f322132c1bb701970)], [⟨(some 3), 4423, 13, false, 1495⟩, ⟨(some 6), 26554, 14, false, 2361⟩], 0x100000000000002000000000000000000000000000000000000001000004000000⟩,
    0⟩,
  ⟨⟨1436, 0, []⟩,
    ⟨1436, rawLanesWithFallback 1436 0 #v[((Nat.shiftLeft 1 1373) ||| (Nat.shiftLeft 1 26075)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26075)), 0, 0, ((Nat.shiftLeft 1 26075)), 0, ((Nat.shiftLeft 1 26075)), 0, 0, ((Nat.shiftLeft 1 26075)), ((Nat.shiftLeft 1 26075)), 0, ((Nat.shiftLeft 1 1373) ||| (Nat.shiftLeft 1 26075)), 0, 0, ((Nat.shiftLeft 1 26075)), 0, 0, 0, 0], [⟨(some 2), 3809, 10, false, 1259⟩, ⟨(some 3), 4433, 10, false, 1509⟩, ⟨(some 4), 1940, 0, true, 1820⟩, ⟨(some 5), 21507, 10, false, 9286⟩], 0x100000001000008020000000080000400000000800000000000040⟩,
    0⟩,
  ⟨⟨1449, 0, []⟩,
    ⟨1449, rawLanesWithFallback 1449 0 #v[0, 0, ((Nat.shiftLeft 1 3481) ||| (Nat.shiftLeft 1 30265) ||| (Nat.shiftLeft 1 31633)), 0, ((Nat.shiftLeft 1 3481) ||| (Nat.shiftLeft 1 30265) ||| (Nat.shiftLeft 1 31633)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3481) ||| (Nat.shiftLeft 1 18385) ||| (Nat.shiftLeft 1 30265)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3481) ||| (Nat.shiftLeft 1 18385) ||| (Nat.shiftLeft 1 30265))], [⟨(some 0), 1452, 0, false, 1452⟩, ⟨(some 1), 16689, 1, false, 5903⟩], 0xc00000000000000000000000000000000c000000000000000000600001800000⟩,
    0⟩,
  ⟨⟨1452, 0, []⟩,
    ⟨1452, rawLanesWithFallback 1452 0 #v[0, (decodePositions 8 0x13590227b03146024a801ad0034b0061e00c00), 0, 0, (decodePositions 8 0x115b0229804512089f40df2008340096200d24), 0, (decodePositions 8 0x115b0229804512089f40df2008340096200d24), ((Nat.shiftLeft 1 3360) ||| (Nat.shiftLeft 1 35304)), 0, 0, ((Nat.shiftLeft 1 3360) ||| (Nat.shiftLeft 1 35304)), 0, (decodePositions 8 0x13590227b03146024a801ad0034b0061e00c00), ((Nat.shiftLeft 1 3360) ||| (Nat.shiftLeft 1 35304)), 0, 0, ((Nat.shiftLeft 1 3360) ||| (Nat.shiftLeft 1 35304)), 0, 0, ((Nat.shiftLeft 1 3360) ||| (Nat.shiftLeft 1 35304)), 0, 0, ((Nat.shiftLeft 1 3360) ||| (Nat.shiftLeft 1 35304)), 0], [⟨(some 2), 1291, 0, false, 1291⟩, ⟨(some 3), 4284, 0, true, 2076⟩, ⟨(some 4), 4555, 10, false, 1291⟩, ⟨(some 5), 21638, 9, false, 1291⟩, ⟨(some 7), 6542, 6, false, 1291⟩], 0x6000000050000000200000000c1200000a0000000101200012000000024000⟩,
    0⟩,
  ⟨⟨1457, 0, []⟩,
    ⟨1457, rawLanesWithFallback 1457 0 #v[0, 0, 0, (decodePositions 12 0x12a72252344956073a90c24a17ef0087f810e1016820235c003080019), 0, (decodePositions 12 0x12d461d7cc087f810e1020a803dd406e280ccc016820235c003080019), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1446, 7, false, 108⟩, ⟨(some 1), 16697, 11, false, 5897⟩, ⟨(some 8), 2989, 7, true, 1495⟩, ⟨(some 9), 31937, 4, false, 6040⟩], 0x303000c0400000000⟩,
    0⟩,
  ⟨⟨1479, 0, []⟩,
    ⟨1479, rawLanesWithFallback 1479 0 #v[0, ((Nat.shiftLeft 1 2248) ||| (Nat.shiftLeft 1 3553)), (decodePositions 4 0x125120594406f1008c8), 0, ((Nat.shiftLeft 1 5713) ||| (Nat.shiftLeft 1 37524)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5713) ||| (Nat.shiftLeft 1 18446)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2248) ||| (Nat.shiftLeft 1 35969))], [⟨(some 0), 1547, 0, false, 1547⟩, ⟨(some 1), 16719, 11, false, 6179⟩, ⟨(some 2), 1245, 0, false, 1245⟩, ⟨(some 7), 6493, 13, false, 848⟩], 0x10000000000000000200000000000000000000000000000000000600041804000⟩,
    0⟩
]

theorem mdmlmPhaseRows6_2_checked : mdmlmPhaseRows6_2.all (fun row => row.check mdmlmPhaseLayer5) = true := by
  decide +kernel

theorem mdmlmPhaseRows6_2_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows6_2 c).Sound 6 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer5_sound mdmlmPhaseRows6_2_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
