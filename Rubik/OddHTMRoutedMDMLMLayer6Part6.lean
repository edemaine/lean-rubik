module

public import Rubik.OddHTMRoutedMDMLMLayer5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows6_6 : List RawMixedReplayRow := [
  ⟨⟨6401, 0, []⟩,
    ⟨6401, rawLanesWithFallback 6401 0 #v[0, ((Nat.shiftLeft 1 22493) ||| (Nat.shiftLeft 1 39800)), ((Nat.shiftLeft 1 20943) ||| (Nat.shiftLeft 1 36087)), 0, 0, 0, ((Nat.shiftLeft 1 22493) ||| (Nat.shiftLeft 1 39800)), (decodePositions 12 0x136f626c004d678921b11530211c031a0057e30aeca1562c27cf84f6d), 0, 0, 0, ((Nat.shiftLeft 1 22493) ||| (Nat.shiftLeft 1 39800)), (decodePositions 4 0x136f0233dc2bee851cf), 0, 0, 0, 0, ((Nat.shiftLeft 1 20943) ||| (Nat.shiftLeft 1 36087)), ((Nat.shiftLeft 1 20943) ||| (Nat.shiftLeft 1 36087)), 0, (decodePositions 12 0x1207e2400847a788cfe1144e1f1a83379055170a5c414afc28e684eff), ((Nat.shiftLeft 1 20943) ||| (Nat.shiftLeft 1 36087)), 0, 0], [⟨none, 6401, 0, false, 6401⟩, ⟨(some 0), 6102, 14, false, 1303⟩, ⟨(some 1), 10718, 2, false, 1120⟩, ⟨(some 3), 9389, 7, true, 3507⟩, ⟨(some 6), 21588, 3, false, 1987⟩, ⟨(some 8), 36040, 8, false, 12866⟩, ⟨(some 9), 7898, 10, true, 7729⟩], 0x406060000040800000000000600c0000000000c0c2000000000180008000⟩,
    0⟩,
  ⟨⟨6405, 0, []⟩,
    ⟨6405, rawLanesWithFallback 6405 0 #v[0, (decodePositions 5 0x7be10a6dc149802800800c7), 0, ((Nat.shiftLeft 1 21084)), (decodePositions 5 0x586f0a4c0140042517831b9), 0, ((Nat.shiftLeft 1 21088)), ((Nat.shiftLeft 1 21076) ||| (Nat.shiftLeft 1 21084)), 0, ((Nat.shiftLeft 1 21088)), ((Nat.shiftLeft 1 21076)), 0, ((Nat.shiftLeft 1 21072) ||| (Nat.shiftLeft 1 21088) ||| (Nat.shiftLeft 1 36184)), 0, ((Nat.shiftLeft 1 21076)), (decodePositions 4 0x11ab01ef842930031b9), 0, (decodePositions 7 0x235603df08536e0a4c01400418dc800c7), (decodePositions 4 0x11ab01ef842930031b9), ((Nat.shiftLeft 1 21084)), 0, 0, 0, (decodePositions 40 0x11f6e23e6847c988d58118de1fa743f4c07dc50fb801effc3df907be40f7c21e0903b22876400d10e1a19c342d066180ab4a156802a69054cb0a9621509829b7052600a4a014004278a84f100945e0e6fc18de031b905e0a0bc000a3c800c7)], [⟨none, 6405, 0, false, 6405⟩, ⟨(some 0), 6097, 3, false, 3094⟩, ⟨(some 1), 10707, 11, false, 1891⟩, ⟨(some 2), 8800, 4, false, 8152⟩, ⟨(some 4), 6987, 0, false, 6987⟩, ⟨(some 7), 26588, 1, false, 17612⟩, ⟨(some 8), 36044, 4, false, 8929⟩, ⟨(some 9), 7911, 0, false, 7911⟩], 0xe5e000000000410210600041008000301000080010000400040002904000005800⟩,
    0⟩,
  ⟨⟨6416, 0, []⟩,
    ⟨6416, rawLanesWithFallback 6416 0 #v[((Nat.shiftLeft 1 21548) ||| (Nat.shiftLeft 1 26044)), 0, 0, ((Nat.shiftLeft 1 21548)), 0, 0, 0, ((Nat.shiftLeft 1 21548) ||| (Nat.shiftLeft 1 26044)), ((Nat.shiftLeft 1 21548) ||| (Nat.shiftLeft 1 26044)), 0, 0, 0, (decodePositions 4 0x11a301ee3c32e405361), ((Nat.shiftLeft 1 21548) ||| (Nat.shiftLeft 1 26044)), 0, 0, ((Nat.shiftLeft 1 21548)), ((Nat.shiftLeft 1 26056) ||| (Nat.shiftLeft 1 36120)), 0, ((Nat.shiftLeft 1 26044)), 0, ((Nat.shiftLeft 1 21345) ||| (Nat.shiftLeft 1 31631)), ((Nat.shiftLeft 1 21548)), 0], [⟨none, 6416, 0, false, 6416⟩, ⟨(some 2), 8819, 0, false, 8819⟩, ⟨(some 3), 9420, 7, true, 1820⟩, ⟨(some 4), 7029, 0, false, 7029⟩, ⟨(some 6), 21507, 10, false, 9286⟩, ⟨(some 8), 36008, 1, true, 747⟩, ⟨(some 9), 7855, 14, false, 7659⟩], 0x7000000100030000100000048600000000000900400000000004000000080⟩,
    0⟩,
  ⟨⟨6422, 0, []⟩,
    ⟨6422, rawLanesWithFallback 6422 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21016) ||| (Nat.shiftLeft 1 36120)), (decodePositions 4 0x130f2234602d7085218), 0, 0, ((Nat.shiftLeft 1 23265) ||| (Nat.shiftLeft 1 39033)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 36014, 1, false, 747⟩, ⟨(some 9), 7853, 10, true, 7659⟩], 0xc0000000600c00000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6446, 0, []⟩,
    ⟨6446, rawLanesWithFallback 6446 0 #v[0, (decodePositions 4 0xe51214ec427a1813d3), ((Nat.shiftLeft 1 21425) ||| (Nat.shiftLeft 1 29321)), 0, 0, 0, (decodePositions 4 0xe51214ec427a1813d3), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21425) ||| (Nat.shiftLeft 1 29321)), 0, 0, 0, 0, 0], [⟨(some 0), 6058, 14, false, 1197⟩, ⟨(some 1), 10775, 11, false, 2121⟩], 0x180000000000000000000000000000000180000000001803000⟩,
    0⟩,
  ⟨⟨6611, 0, []⟩,
    ⟨6611, rawLanesWithFallback 6611 0 #v[0, 0, ((Nat.shiftLeft 1 23718) ||| (Nat.shiftLeft 1 27937)), 0, ((Nat.shiftLeft 1 27937) ||| (Nat.shiftLeft 1 39174)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23718)), 0, ((Nat.shiftLeft 1 23718) ||| (Nat.shiftLeft 1 27937)), ((Nat.shiftLeft 1 23718) ||| (Nat.shiftLeft 1 34945)), 0, 0, ((Nat.shiftLeft 1 34945) ||| (Nat.shiftLeft 1 39174)), 0, 0, ((Nat.shiftLeft 1 23718) ||| (Nat.shiftLeft 1 34945) ||| (Nat.shiftLeft 1 39174)), 0, 0, 0, 0, ((Nat.shiftLeft 1 27937) ||| (Nat.shiftLeft 1 39174))], [⟨(some 2), 5840, 6, true, 1312⟩, ⟨(some 4), 9968, 15, true, 1312⟩, ⟨(some 8), 38875, 2, true, 5441⟩, ⟨(some 9), 6994, 7, true, 5441⟩], 0x400000000000010800000001000000400040002000000000000020000002000000⟩,
    0⟩,
  ⟨⟨6615, 0, []⟩,
    ⟨6615, rawLanesWithFallback 6615 0 #v[0, 0, (decodePositions 8 0x1322e264044413071e70db021859c2e5b85ca6), 0, (decodePositions 8 0x1322e264244c8309901107b21b60430b385c46), 0, 0, 0, 0, (decodePositions 8 0x107b21b60430b385cb70b952172982e5085c46), 0, (decodePositions 8 0x132c22645c4c8089459107b2172dc2e5305c46), (decodePositions 8 0x132c2251644413071e70b96e172a42e5305ca1), 0, 0, (decodePositions 8 0x13212264184413071e70db021859c2e5485ca1), (decodePositions 8 0x132c023350441006d800b88014790250e048ac), 0, (decodePositions 7 0x265844c8489906128b220f642e5085c46), 0, (decodePositions 16 0x132ce264504c8008a101112822200441386d870da681b4802e5a05ca00b88e13c60078800da8), 0, 0, (decodePositions 8 0x132c22645c4c848990613202251644413071e7)], [⟨(some 0), 6611, 0, false, 6611⟩, ⟨(some 1), 10935, 3, false, 6611⟩, ⟨(some 2), 5854, 0, false, 5854⟩, ⟨(some 3), 9238, 14, false, 6950⟩, ⟨(some 4), 9982, 14, true, 1291⟩, ⟨(some 6), 22021, 10, false, 6950⟩, ⟨(some 8), 38870, 1, false, 6987⟩, ⟨(some 9), 6987, 0, false, 6987⟩], 0x41c0000060600085800606c2c00000426d0c0020700000000000226001a1800000⟩,
    0⟩,
  ⟨⟨6620, 0, []⟩,
    ⟨6620, rawLanesWithFallback 6620 0 #v[((Nat.shiftLeft 1 5335) ||| (Nat.shiftLeft 1 23167)), (decodePositions 6 0x35ac85a790b40e054c40a6880127), 0, ((Nat.shiftLeft 1 5335)), 0, ((Nat.shiftLeft 1 23167)), 0, 0, ((Nat.shiftLeft 1 23167)), 0, ((Nat.shiftLeft 1 23167)), 0, 0, ((Nat.shiftLeft 1 5335)), ((Nat.shiftLeft 1 5335)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23167)), 0, 0, ((Nat.shiftLeft 1 5335)), 0], [⟨(some 0), 6600, 8, false, 11⟩, ⟨(some 1), 10940, 11, false, 6620⟩, ⟨(some 2), 5849, 0, false, 5849⟩, ⟨(some 3), 9233, 6, true, 6117⟩, ⟨(some 4), 9977, 15, true, 1259⟩, ⟨(some 6), 22029, 4, true, 6117⟩], 0x2000000020000000000000401000000020000008000000100001000000b010⟩,
    0⟩,
  ⟨⟨6797, 0, []⟩,
    ⟨6797, rawLanesWithFallback 6797 0 #v[0, (decodePositions 4 0xc17e173042dd484fcd), (decodePositions 4 0xb98216ea41a1482a50), 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xb98216ea41a1482a50), 0, 0, 0, ((Nat.shiftLeft 1 14424) ||| (Nat.shiftLeft 1 14785)), 0, (decodePositions 4 0xc17e173042dd484fcd), 0, 0, 0, ((Nat.shiftLeft 1 14424) ||| (Nat.shiftLeft 1 14785)), 0, 0], [⟨none, 6797, 0, false, 6797⟩, ⟨(some 2), 6113, 0, false, 6113⟩, ⟨(some 3), 8903, 1, true, 3767⟩, ⟨(some 4), 9626, 11, true, 9066⟩, ⟨(some 7), 27083, 12, false, 11733⟩], 0x8000000008000000200000000040000000000000000000000002008000⟩,
    0⟩,
  ⟨⟨6814, 0, []⟩,
    ⟨6814, rawLanesWithFallback 6814 0 #v[((Nat.shiftLeft 1 18124) ||| (Nat.shiftLeft 1 23359)), 0, 0, (decodePositions 10 0x4d37868490c49a16bc42c770589a065dc0afb415d080bf1), 0, ((Nat.shiftLeft 1 18124)), 0, ((Nat.shiftLeft 1 18124) ||| (Nat.shiftLeft 1 23359)), 0, ((Nat.shiftLeft 1 23361) ||| (Nat.shiftLeft 1 33633)), ((Nat.shiftLeft 1 18124) ||| (Nat.shiftLeft 1 23359)), 0, (decodePositions 4 0x106c216d04236c032a4), ((Nat.shiftLeft 1 23359)), 0, 0, (decodePositions 6 0x4d378839e0b5e2126902372832ee), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12964) ||| (Nat.shiftLeft 1 18136))], [⟨(some 0), 7133, 4, true, 1245⟩, ⟨(some 2), 6117, 0, false, 6117⟩, ⟨(some 3), 8884, 15, false, 1820⟩, ⟨(some 4), 9639, 0, false, 9639⟩, ⟨(some 5), 1891, 0, false, 1891⟩, ⟨(some 7), 27090, 11, false, 12866⟩, ⟨(some 8), 38479, 6, false, 7628⟩], 0x200000000000000000022000000010008000140800000800001000048400000008⟩,
    0⟩,
  ⟨⟨6875, 0, []⟩,
    ⟨6875, rawLanesWithFallback 6875 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xc32e16d742da105117), 0, 0, (decodePositions 4 0xc32e1445c1d6903a75), 0, 0, 0, 0, 0, (decodePositions 4 0x75a40e9d419b682cda), 0, 0], [⟨(some 2), 6158, 6, true, 1193⟩, ⟨(some 7), 26933, 5, true, 6797⟩], 0x800000000000000001000000008000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6932, 0, []⟩,
    ⟨6932, rawLanesWithFallback 6932 0 #v[0, 0, ((Nat.shiftLeft 1 6327) ||| (Nat.shiftLeft 1 39357)), 0, ((Nat.shiftLeft 1 16979) ||| (Nat.shiftLeft 1 39357)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6327) ||| (Nat.shiftLeft 1 23601)), 0, ((Nat.shiftLeft 1 16979) ||| (Nat.shiftLeft 1 23601)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 38362, 13, false, 7659⟩, ⟨(some 9), 6861, 11, true, 5849⟩], 0xc00002000000000000020000180000000⟩,
    0⟩,
  ⟨⟨6945, 0, []⟩,
    ⟨6945, rawLanesWithFallback 6945 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xb61e0cc2c181382b57), 0, 0, 0, (decodePositions 4 0x10eb219f4829cb00521), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9066, 0, false, 9066⟩], 0x2000000000020000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6950, 0, []⟩,
    ⟨6950, rawLanesWithFallback 6950 0 #v[0, (decodePositions 4 0x132d2265902e2485c44), 0, 0, (decodePositions 6 0x4cba89969132c8265842e2885c46), 0, (decodePositions 4 0x132d2265902e2485c44), 0, 0, (decodePositions 4 0xb8a2171242e2305c44), 0, 0, (decodePositions 6 0x4cba899610b8a2171242e2305c44), 0, 0, 0, 0, ((Nat.shiftLeft 1 23620) ||| (Nat.shiftLeft 1 23625)), 0, 0, 0, ((Nat.shiftLeft 1 39268) ||| (Nat.shiftLeft 1 39273)), 0, (decodePositions 4 0x132ea265a44cb209961)], [⟨(some 0), 6994, 7, true, 5441⟩, ⟨(some 1), 11270, 6, true, 5441⟩, ⟨(some 4), 9798, 8, true, 9294⟩, ⟨(some 8), 38342, 3, false, 6955⟩, ⟨(some 9), 6955, 0, false, 6955⟩], 0x40c000100000000001000000000000606000002030000000180060600000003000⟩,
    0⟩,
  ⟨⟨6955, 0, []⟩,
    ⟨6955, rawLanesWithFallback 6955 0 #v[0, (decodePositions 5 0x99620b896171082d4280252), 0, (decodePositions 12 0x132e8265a04cb289960110501b6582e2805c470b12615344243d80d61), (decodePositions 5 0x99620b896171082c96046b0), 0, (decodePositions 5 0x99620b896171082d0901606), 0, 0, (decodePositions 7 0x26588441586d8f0b896171082c96046b0), ((Nat.shiftLeft 1 23621) ||| (Nat.shiftLeft 1 23624)), 0, (decodePositions 5 0x99620b89617108285c03384), 0, (decodePositions 12 0x132e8265a04cb2899601104a1b6342e2805c470a4e4140941a4a8210e), 0, 0, (decodePositions 6 0x4cb10882b0db1e1712c2d0901606), 0, ((Nat.shiftLeft 1 23621) ||| (Nat.shiftLeft 1 23624)), 0, (decodePositions 7 0x26588441586d8f0b896171082d4280252), 0, (decodePositions 6 0x4cb10882b0db1e1712c285c03384)], [⟨none, 6955, 0, false, 6955⟩, ⟨(some 0), 6987, 0, false, 6987⟩, ⟨(some 1), 11275, 9, false, 6987⟩, ⟨(some 2), 6128, 15, false, 299⟩, ⟨(some 3), 9064, 10, true, 6987⟩, ⟨(some 4), 9813, 10, true, 7169⟩, ⟨(some 5), 1661, 4, false, 299⟩, ⟨(some 6), 21943, 4, true, 6987⟩, ⟨(some 7), 26999, 6, true, 7169⟩, ⟨(some 8), 38347, 9, false, 6950⟩, ⟨(some 9), 6950, 0, false, 6950⟩], 0x6100014000002400308000001818003090000523100000020c00261c0c00009800⟩,
    0⟩,
  ⟨⟨6987, 0, []⟩,
    ⟨6987, rawLanesWithFallback 6987 0 #v[0, (decodePositions 4 0x11104172882d47002af), (decodePositions 4 0x1321622208369905cab), 0, (decodePositions 5 0x6d320b94414020248603508), 0, (decodePositions 4 0x11104172882d078165d), 0, 0, 0, 0, (decodePositions 4 0x1321622208369905cab), 0, 0, 0, (decodePositions 4 0x1321622208369905cab), ((Nat.shiftLeft 1 23717) ||| (Nat.shiftLeft 1 23720)), (decodePositions 7 0x2642c444106d320b956172882d47002af), ((Nat.shiftLeft 1 27954) ||| (Nat.shiftLeft 1 34946) ||| (Nat.shiftLeft 1 39179)), 0, 0, (decodePositions 7 0x2642c444106d320b956172882d078165d), 0, (decodePositions 6 0x4c8585cab0b0e814020248603508)], [⟨none, 6987, 0, false, 6987⟩, ⟨(some 0), 6955, 0, false, 6955⟩, ⟨(some 1), 11307, 5, false, 6955⟩, ⟨(some 2), 6405, 0, false, 6405⟩, ⟨(some 3), 8800, 4, false, 8152⟩, ⟨(some 6), 22089, 7, false, 8152⟩, ⟨(some 8), 38684, 2, false, 9055⟩, ⟨(some 9), 6615, 0, false, 6615⟩], 0x32001410000010410a00842000000000500000000000002080001900120009000⟩,
    0⟩,
  ⟨⟨7007, 0, []⟩,
    ⟨7007, rawLanesWithFallback 7007 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 17248) ||| (Nat.shiftLeft 1 39448)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6055) ||| (Nat.shiftLeft 1 23191)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 38675, 2, false, 7647⟩, ⟨(some 9), 6620, 0, false, 6620⟩], 0x2000000000000020000000000000⟩,
    0⟩,
  ⟨⟨7029, 0, []⟩,
    ⟨7029, rawLanesWithFallback 7029 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23049)), 0, ((Nat.shiftLeft 1 18652)), 0, 0, ((Nat.shiftLeft 1 23049)), ((Nat.shiftLeft 1 18652)), 0, 0, 0, 0, ((Nat.shiftLeft 1 18652)), 0, 0, ((Nat.shiftLeft 1 23049)), 0], [⟨(some 2), 6416, 0, false, 6416⟩, ⟨(some 3), 8819, 0, false, 8819⟩, ⟨(some 4), 9420, 7, true, 1820⟩, ⟨(some 5), 1940, 0, true, 1820⟩], 0x20000000200000000000010010000000100000200000000000000000000000⟩,
    0⟩,
  ⟨⟨7067, 0, []⟩,
    ⟨7067, rawLanesWithFallback 7067 0 #v[0, 0, (decodePositions 8 0x10dfc21b80413385bd20b4d21656c247a82c80), 0, 0, 0, 0, 0, 0, (decodePositions 4 0x104ce16f482d34848f5), 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x104ce16f482d34848f5), 0, 0, 0, 0, 0, 0], [⟨(some 4), 9443, 7, false, 2039⟩, ⟨(some 5), 2039, 0, false, 2039⟩], 0x1000000000000000000000200000000000000000018000000⟩,
    0⟩,
  ⟨⟨7121, 0, []⟩,
    ⟨7121, rawLanesWithFallback 7121 0 #v[0, (decodePositions 4 0xf8b016b28284f80185), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 389) ||| (Nat.shiftLeft 1 20639)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 389) ||| (Nat.shiftLeft 1 31832)), 0, ((Nat.shiftLeft 1 20639) ||| (Nat.shiftLeft 1 31832))], [⟨(some 2), 5924, 0, false, 5924⟩, ⟨(some 7), 27304, 4, false, 12329⟩], 0x200000800000000000000001000000000000000000000000000000000000004000⟩,
    0⟩,
  ⟨⟨7124, 0, []⟩,
    ⟨7124, rawLanesWithFallback 7124 0 #v[0, (decodePositions 4 0xb592149fc19b580365), 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xb5920cdac187c82a85), 0, 0, 0, (decodePositions 4 0x112e419560293f80365), 0, 0, 0, 0, 0, (decodePositions 4 0x112e419560187c82a85), 0, 0], [⟨(some 3), 8687, 13, false, 3767⟩, ⟨(some 6), 22221, 4, true, 6040⟩], 0x400000000000000002000000000100000000000000000000000000008000⟩,
    0⟩,
  ⟨⟨7136, 0, []⟩,
    ⟨7136, rawLanesWithFallback 7136 0 #v[0, ((Nat.shiftLeft 1 20427) ||| (Nat.shiftLeft 1 23603)), 0, 0, ((Nat.shiftLeft 1 21010) ||| (Nat.shiftLeft 1 23603)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21010) ||| (Nat.shiftLeft 1 23603)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20427) ||| (Nat.shiftLeft 1 23603)), 0, 0], [⟨(some 0), 6805, 12, false, 2121⟩, ⟨(some 1), 11456, 11, false, 6814⟩], 0x10000000000000000000000000000000030000000000000600000001000⟩,
    0⟩,
  ⟨⟨7141, 0, []⟩,
    ⟨7141, rawLanesWithFallback 7141 0 #v[0, 0, 0, 0, 0, (decodePositions 12 0x13736266984ae5890f7121bc170742dab85af10b13815f2815d180bf3), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 12 0x1334c25f58487b890de1147c170742dab85af10abc613b6c236501aba), 0, 0, 0], [⟨(some 0), 6800, 6, true, 2039⟩, ⟨(some 1), 11461, 11, false, 6797⟩, ⟨(some 8), 38537, 1, false, 1245⟩, ⟨(some 9), 7136, 0, false, 7136⟩], 0x6060000000000000000000000000000000000000030300000000000000⟩,
    0⟩,
  ⟨⟨7169, 0, []⟩,
    ⟨7169, rawLanesWithFallback 7169 0 #v[0, (decodePositions 4 0xb37e1427c0a6d80185), ((Nat.shiftLeft 1 39478)), 0, (decodePositions 4 0x1346c16e342cdf847bc), 0, ((Nat.shiftLeft 1 389) ||| (Nat.shiftLeft 1 5339) ||| (Nat.shiftLeft 1 23045)), (decodePositions 4 0xb62616acc0a9a8018b), 0, 0, ((Nat.shiftLeft 1 23165)), ((Nat.shiftLeft 1 23171)), 0, 0, 0, ((Nat.shiftLeft 1 23171)), ((Nat.shiftLeft 1 23051) ||| (Nat.shiftLeft 1 23165)), (decodePositions 5 0x9a361135a1b0202dcb05b8d), ((Nat.shiftLeft 1 39478)), ((Nat.shiftLeft 1 23051)), (decodePositions 10 0x4d4789a2f133ac2615844d9089520d8c41b0082dc785b2f), ((Nat.shiftLeft 1 20639) ||| (Nat.shiftLeft 1 22975) ||| (Nat.shiftLeft 1 23446)), 0, (decodePositions 6 0x44d686c080b40a1427c1a2400185)], [⟨none, 7169, 0, false, 7169⟩, ⟨(some 0), 6774, 5, true, 299⟩, ⟨(some 1), 11489, 11, false, 7169⟩, ⟨(some 2), 5996, 0, false, 5996⟩, ⟨(some 3), 8657, 13, false, 165⟩, ⟨(some 4), 9932, 1, false, 8204⟩, ⟨(some 5), 2116, 4, false, 448⟩, ⟨(some 6), 22283, 4, true, 6405⟩, ⟨(some 7), 27328, 11, false, 12928⟩, ⟨(some 8), 38610, 2, false, 9294⟩], 0x214000e020600480008020400000000004000100000040c208002600008001c800⟩,
    0⟩,
  ⟨⟨7389, 0, []⟩,
    ⟨7389, rawLanesWithFallback 7389 0 #v[0, (decodePositions 8 0x101761c5342c5e857330aad60af541039801a5), ((Nat.shiftLeft 1 21867) ||| (Nat.shiftLeft 1 29005)), 0, ((Nat.shiftLeft 1 11221) ||| (Nat.shiftLeft 1 32955)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21867) ||| (Nat.shiftLeft 1 22717)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22717) ||| (Nat.shiftLeft 1 29005)), ((Nat.shiftLeft 1 8307) ||| (Nat.shiftLeft 1 11221)), 0, 0, ((Nat.shiftLeft 1 8307) ||| (Nat.shiftLeft 1 32955)), 0, 0], [⟨(some 0), 9553, 8, false, 321⟩, ⟨(some 1), 12308, 0, false, 12308⟩, ⟨(some 2), 7259, 7, false, 1245⟩, ⟨(some 7), 28244, 11, false, 7628⟩], 0x40000004000200000000000006000000000000000000000800001883000⟩,
    0⟩,
  ⟨⟨7397, 0, []⟩,
    ⟨7397, rawLanesWithFallback 7397 0 #v[((Nat.shiftLeft 1 22600) ||| (Nat.shiftLeft 1 24907)), 0, 0, (decodePositions 11 0x251c844350614b0c17c1519c2831839c0070b20a39813bf8088f), (decodePositions 4 0xc2721730c2c2204fd8), ((Nat.shiftLeft 1 22600)), 0, 0, 0, ((Nat.shiftLeft 1 23747) ||| (Nat.shiftLeft 1 24889)), ((Nat.shiftLeft 1 22600) ||| (Nat.shiftLeft 1 24907)), 0, 0, ((Nat.shiftLeft 1 24907)), ((Nat.shiftLeft 1 22600)), 0, ((Nat.shiftLeft 1 22600) ||| (Nat.shiftLeft 1 24907)), 0, 0, ((Nat.shiftLeft 1 22600)), (decodePositions 14 0x49408886a10c32185e02a33839c0070b20d4801a1402cad054a20a39813bf8088f), 0, 0, ((Nat.shiftLeft 1 20440) ||| (Nat.shiftLeft 1 22596))], [⟨none, 7397, 0, false, 7397⟩, ⟨(some 0), 9550, 5, false, 2721⟩, ⟨(some 2), 7301, 13, false, 3094⟩, ⟨(some 4), 7898, 10, true, 7729⟩, ⟨(some 5), 3077, 4, false, 471⟩, ⟨(some 7), 28283, 11, false, 7911⟩, ⟨(some 8), 37894, 12, false, 7882⟩], 0x400000010200200000001000004800000000a0100000000008004041600000001⟩,
    0⟩,
  ⟨⟨7408, 0, []⟩,
    ⟨7408, rawLanesWithFallback 7408 0 #v[0, 0, ((Nat.shiftLeft 1 9569) ||| (Nat.shiftLeft 1 14873) ||| (Nat.shiftLeft 1 21929)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9569) ||| (Nat.shiftLeft 1 14873) ||| (Nat.shiftLeft 1 21929)), 0, ((Nat.shiftLeft 1 14873) ||| (Nat.shiftLeft 1 21929) ||| (Nat.shiftLeft 1 22745)), ((Nat.shiftLeft 1 14873) ||| (Nat.shiftLeft 1 21929) ||| (Nat.shiftLeft 1 22745)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 9535, 0, false, 9535⟩, ⟨(some 1), 12316, 0, false, 12316⟩], 0x600c000030000000000000000001800000⟩,
    0⟩,
  ⟨⟨7412, 0, []⟩,
    ⟨7412, rawLanesWithFallback 7412 0 #v[0, ((Nat.shiftLeft 1 18563) ||| (Nat.shiftLeft 1 22729) ||| (Nat.shiftLeft 1 40239)), ((Nat.shiftLeft 1 18563) ||| (Nat.shiftLeft 1 19302) ||| (Nat.shiftLeft 1 40239)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18563) ||| (Nat.shiftLeft 1 22729) ||| (Nat.shiftLeft 1 40239)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18563) ||| (Nat.shiftLeft 1 19302) ||| (Nat.shiftLeft 1 40239)), 0, 0], [⟨(some 8), 37872, 1, false, 29424⟩, ⟨(some 9), 5903, 0, false, 5903⟩], 0x30000000000000000c0000000000000000000000000000000000180300000⟩,
    0⟩,
  ⟨⟨7427, 0, []⟩,
    ⟨7427, rawLanesWithFallback 7427 0 #v[0, 0, ((Nat.shiftLeft 1 21955) ||| (Nat.shiftLeft 1 33356)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21955) ||| (Nat.shiftLeft 1 22792)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5513) ||| (Nat.shiftLeft 1 21955)), 0, 0], [⟨(some 0), 9519, 13, false, 8819⟩, ⟨(some 1), 12343, 9, false, 7756⟩], 0x10000000000000000000000006000000000000000000000000001800000⟩,
    0⟩,
  ⟨⟨7628, 0, []⟩,
    ⟨7628, rawLanesWithFallback 7628 0 #v[0, ((Nat.shiftLeft 1 22137)), ((Nat.shiftLeft 1 22137)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 159) ||| (Nat.shiftLeft 1 22335)), 0, 0, 0, ((Nat.shiftLeft 1 159) ||| (Nat.shiftLeft 1 22335)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 7628, 0, false, 7628⟩, ⟨(some 0), 9912, 3, true, 343⟩, ⟨(some 1), 12644, 6, false, 6814⟩], 0xc0000000000c000000000000000000000000400800⟩,
    0⟩,
  ⟨⟨7633, 0, []⟩,
    ⟨7633, rawLanesWithFallback 7633 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23603)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22983)), 0, 0, ((Nat.shiftLeft 1 23603)), ((Nat.shiftLeft 1 22983)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22983)), 0, 0, ((Nat.shiftLeft 1 23603)), 0], [⟨(some 2), 7659, 0, false, 7659⟩, ⟨(some 3), 7565, 15, true, 1951⟩, ⟨(some 4), 7608, 9, false, 343⟩, ⟨(some 5), 3313, 10, false, 343⟩], 0x100000000100000000000008008000000080000000000002000000000000000⟩,
    0⟩,
  ⟨⟨7647, 0, []⟩,
    ⟨7647, rawLanesWithFallback 7647 0 #v[0, 0, 0, ((Nat.shiftLeft 1 22876)), (decodePositions 4 0x138b021520383405958), ((Nat.shiftLeft 1 28788)), 0, 0, ((Nat.shiftLeft 1 28788)), 0, ((Nat.shiftLeft 1 28788)), 0, (decodePositions 4 0xe0f01c1a02cb405958), ((Nat.shiftLeft 1 22876)), ((Nat.shiftLeft 1 22876)), 0, ((Nat.shiftLeft 1 22876) ||| (Nat.shiftLeft 1 28788)), 0, 0, ((Nat.shiftLeft 1 28788)), 0, 0, ((Nat.shiftLeft 1 22876)), 0], [⟨(some 2), 7663, 6, true, 7659⟩, ⟨(some 3), 7574, 6, true, 471⟩, ⟨(some 4), 7630, 5, true, 1355⟩, ⟨(some 6), 20485, 2, true, 471⟩, ⟨(some 8), 37643, 8, false, 7647⟩, ⟨(some 9), 6177, 0, false, 6177⟩], 0x200000000100000001000002008010000080000800000000860004000000000⟩,
    0⟩
]

theorem mdmlmPhaseRows6_6_checked : mdmlmPhaseRows6_6.all (fun row => row.check mdmlmPhaseLayer5) = true := by
  decide +kernel

theorem mdmlmPhaseRows6_6_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows6_6 c).Sound 6 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer5_sound mdmlmPhaseRows6_6_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
