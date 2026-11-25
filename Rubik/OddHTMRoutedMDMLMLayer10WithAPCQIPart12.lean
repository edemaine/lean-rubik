module

public import Rubik.OddHTMRoutedMDMLMLayer9WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows10_12 : List RawMixedReplayRow := [
  ⟨⟨766, 0, []⟩,
    ⟨766, rawLanesWithFallback 766 0 #v[0, ((Nat.shiftLeft 1 16566)), 0, ((Nat.shiftLeft 1 15199)), 0, ((Nat.shiftLeft 1 921)), 0, ((Nat.shiftLeft 1 5774) ||| (Nat.shiftLeft 1 16574)), 0, ((Nat.shiftLeft 1 5967)), ((Nat.shiftLeft 1 16655)), 0, ((Nat.shiftLeft 1 16566)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15215)), 0, 0, 0, 0, 0], [⟨(some 0), 821, 10, false, 291⟩, ⟨(some 1), 15166, 7, false, 298⟩, ⟨(some 3), 4965, 0, true, 1049⟩, ⟨(some 7), 6186, 5, true, 767⟩, ⟨(some 9), 32686, 1, false, 6421⟩], 0x4000000000000000010000010080000040020000000400008000⟩,
    0⟩,
  ⟨⟨767, ((Nat.shiftLeft 1 18460)), [⟨(some 3), 4964, 10, false, 1027⟩]⟩,
    ⟨767, rawLanesWithFallback 767 0 #v[(decodePositions 8 0x119da21a1c3c79078f10ef3a1dc00240b8032d), (decodePositions 5 0x77ec09f461082820bc02de2), ((Nat.shiftLeft 1 26191)), (decodePositions 18 0x4813878f90bb4e13b1c25ed03ff107c560eb04177982944038ae070fc04bf8096900d1600dec019e00319), (decodePositions 15 0x268e83e13075a90cdbe18f7c28cb8481d07c7e0b72816e182c47056080419c082900438), (decodePositions 10 0x3b1704e7a096be125f01f1183b640378c06d840bc20033c), (decodePositions 9 0x921811e5e1d0a03951866df05b860887c02a300438), (decodePositions 12 0x11b1e211fc3bc4849e609344116cc21cf8438b086301082c1bb882df7), ((Nat.shiftLeft 1 18455)), ((Nat.shiftLeft 1 16046)), (decodePositions 15 0x1eb9032aa852310896210e2c202303e23078d40ee1c1db202b7f0445c0715c0dff80074), (decodePositions 7 0x1520c27d484b6e08414105e01ee380481), (decodePositions 7 0x248bc3ee987c260a8ce13ea41f9b81067), (decodePositions 12 0xf1f21e3c427e784318083680ee1c1b2982d96012fe01e10024980319), (decodePositions 4 0xef1210e2c202303653), (decodePositions 19 0x212043d6b068870aade13ea4240e8417a07c720f7f01eb802ee20381a06ab80d17819e7020ce01518021e80426), (decodePositions 6 0x3d72078f2092f80eb04019e000ac), 0, ((Nat.shiftLeft 1 4199)), (decodePositions 9 0x78f20a4621121021c58404607c780eb0404dc00074), ((Nat.shiftLeft 1 7041) ||| (Nat.shiftLeft 1 30962)), (decodePositions 6 0x44ad07dd30f84c105e01eb802777), 0, (decodePositions 6 0x3ff405483089b4105e016f10229f)], [⟨(some 0), 820, 4, true, 61⟩, ⟨(some 1), 15167, 11, false, 1089⟩, ⟨(some 2), 4106, 9, false, 1106⟩, ⟨(some 4), 1601, 0, true, 1437⟩, ⟨(some 5), 21187, 5, true, 6307⟩, ⟨(some 7), 6187, 5, true, 5807⟩, ⟨(some 8), 1363, 0, false, 1363⟩, ⟨(some 9), 32687, 1, false, 6417⟩], 0x2c0000a0204c0c10000644cdd8111312805189804004c8d81b1222cc4c10004406⟩,
    0⟩,
  ⟨⟨780, 0, []⟩,
    ⟨780, rawLanesWithFallback 780 0 #v[0, ((Nat.shiftLeft 1 1252) ||| (Nat.shiftLeft 1 2439) ||| (Nat.shiftLeft 1 21138)), 0, ((Nat.shiftLeft 1 11190) ||| (Nat.shiftLeft 1 39458)), 0, ((Nat.shiftLeft 1 36213) ||| (Nat.shiftLeft 1 39458)), ((Nat.shiftLeft 1 1252)), 0, ((Nat.shiftLeft 1 11190)), ((Nat.shiftLeft 1 1252)), ((Nat.shiftLeft 1 3878) ||| (Nat.shiftLeft 1 11190)), 0, 0, 0, ((Nat.shiftLeft 1 39458)), 0, 0, ((Nat.shiftLeft 1 1252)), 0, 0, 0, ((Nat.shiftLeft 1 1252) ||| (Nat.shiftLeft 1 18418)), ((Nat.shiftLeft 1 7340)), 0], [⟨(some 2), 4149, 0, true, 1193⟩, ⟨(some 7), 6158, 6, true, 1193⟩, ⟨(some 8), 1332, 15, false, 964⟩, ⟨(some 9), 32700, 6, true, 791⟩], 0x401800000000008000000002000000000020041000004008000001000380000⟩,
    0⟩,
  ⟨⟨783, 0, []⟩,
    ⟨783, rawLanesWithFallback 783 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39319)), 0, 0, ((Nat.shiftLeft 1 3909)), 0, 0, ((Nat.shiftLeft 1 3909)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3909))], [⟨(some 1), 15183, 11, false, 971⟩], 0x8000000000000000000000800000004000000020000000000000000000000000⟩,
    0⟩,
  ⟨⟨785, 0, []⟩,
    ⟨785, rawLanesWithFallback 785 0 #v[0, ((Nat.shiftLeft 1 36121)), ((Nat.shiftLeft 1 1146) ||| (Nat.shiftLeft 1 30181) ||| (Nat.shiftLeft 1 36238)), 0, 0, ((Nat.shiftLeft 1 958) ||| (Nat.shiftLeft 1 1006) ||| (Nat.shiftLeft 1 37658)), ((Nat.shiftLeft 1 30181)), 0, 0, (decodePositions 4 0xde3404e70023d002fe), 0, ((Nat.shiftLeft 1 30181)), ((Nat.shiftLeft 1 773)), 0, 0, ((Nat.shiftLeft 1 766)), ((Nat.shiftLeft 1 1432) ||| (Nat.shiftLeft 1 24639)), 0, ((Nat.shiftLeft 1 1146) ||| (Nat.shiftLeft 1 4194) ||| (Nat.shiftLeft 1 9477)), ((Nat.shiftLeft 1 1282) ||| (Nat.shiftLeft 1 1429)), 0, ((Nat.shiftLeft 1 2435) ||| (Nat.shiftLeft 1 4194) ||| (Nat.shiftLeft 1 29298)), ((Nat.shiftLeft 1 24639)), 0], [⟨(some 2), 4146, 0, true, 1266⟩, ⟨(some 3), 4978, 5, false, 1126⟩, ⟨(some 4), 1617, 0, true, 1007⟩, ⟨(some 6), 26225, 3, false, 11855⟩, ⟨(some 8), 1337, 1, true, 1217⟩, ⟨(some 9), 32705, 4, false, 6425⟩], 0x1001080008002400040001000000080040000480000000430000000024100000⟩,
    0⟩,
  ⟨⟨788, 0, []⟩,
    ⟨788, rawLanesWithFallback 788 0 #v[0, 0, ((Nat.shiftLeft 1 5883) ||| (Nat.shiftLeft 1 15851)), 0, ((Nat.shiftLeft 1 841) ||| (Nat.shiftLeft 1 5883)), 0, ((Nat.shiftLeft 1 5883) ||| (Nat.shiftLeft 1 15851)), 0, 0, ((Nat.shiftLeft 1 25087)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5883) ||| (Nat.shiftLeft 1 15851)), 0, ((Nat.shiftLeft 1 15851)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25087))], [⟨(some 4), 1621, 0, true, 1147⟩, ⟨(some 5), 21165, 4, true, 6785⟩, ⟨(some 8), 1340, 0, false, 1340⟩], 0x40000000000000010000048000000000000000200000008800022000088000000⟩,
    0⟩,
  ⟨⟨789, 0, []⟩,
    ⟨789, rawLanesWithFallback 789 0 #v[(decodePositions 7 0x1e494200383e8502b86013f4018480211), ((Nat.shiftLeft 1 1214) ||| (Nat.shiftLeft 1 5527) ||| (Nat.shiftLeft 1 32551)), (decodePositions 8 0xff3e1e4e4324c85d210882a0eb2c15eb01b78), 0, (decodePositions 4 0xf21205704025f0037c), ((Nat.shiftLeft 1 36471)), (decodePositions 7 0x234bc3c9c8649909ca20f74417168022f), (decodePositions 10 0x378d85d1f092520f7541d9882dd7055c20a6180118801b1), (decodePositions 6 0x473b8653007d0a0f7401e9f801b1), (decodePositions 5 0x7f9f07f1c0565c025f00396), ((Nat.shiftLeft 1 549) ||| (Nat.shiftLeft 1 1277)), ((Nat.shiftLeft 1 1214) ||| (Nat.shiftLeft 1 13879) ||| (Nat.shiftLeft 1 16190)), (decodePositions 5 0x81d907e7c072840325004be), ((Nat.shiftLeft 1 777) ||| (Nat.shiftLeft 1 2281) ||| (Nat.shiftLeft 1 20904)), 0, ((Nat.shiftLeft 1 1214) ||| (Nat.shiftLeft 1 16405) ||| (Nat.shiftLeft 1 23841)), 0, (decodePositions 7 0x1eea02e9083f8e0759607284025f00330), (decodePositions 4 0xc932100541ff803acb), (decodePositions 4 0xca9e0fe441dbc801b1), 0, (decodePositions 6 0x3c9c8649908dbe100541f0780328), 0, (decodePositions 4 0x802a05b8801cb00330)], [⟨(some 0), 793, 3, true, 210⟩, ⟨(some 2), 4139, 0, true, 1359⟩, ⟨(some 3), 4987, 10, false, 1004⟩, ⟨(some 4), 1620, 6, false, 1140⟩, ⟨(some 5), 21164, 6, false, 6773⟩, ⟨(some 6), 26229, 6, false, 9657⟩, ⟨(some 7), 6164, 0, false, 6164⟩, ⟨(some 8), 1341, 0, false, 1341⟩, ⟨(some 9), 32709, 6, false, 6441⟩], 0x61000114000510e030c000680000c01080300280c1403140a8100180004408c10a⟩,
    0⟩,
  ⟨⟨791, 0, []⟩,
    ⟨791, rawLanesWithFallback 791 0 #v[(decodePositions 8 0x120941ec30392505d3a04b2807f240f858149c), 0, 0, (decodePositions 13 0x9a9713172241283bf585a2c086740f8381e100387303a9604048056880547), ((Nat.shiftLeft 1 5721)), (decodePositions 13 0x925211b46211b433db066510caea0faac1f0703c200774a0815c076c00443), 0, (decodePositions 12 0x1394c26a5c4bff878cd0d6d81905416e902ae10439607c9c0f8581859), (decodePositions 11 0x26a5c482508d260f6341b95c348d04c4607afe0f5980e6b80cce), 0, (decodePositions 22 0x4ce8093c10fe4c1ec30320a85d830aa6413b1c219d03d66061f20ab8410da0201f0354806a5c0b098149c0200a03b4c02a38030c), ((Nat.shiftLeft 1 12290)), ((Nat.shiftLeft 1 15746)), (decodePositions 10 0x492908cb20f6341e5f036618641508d0a10ea00ea580502), (decodePositions 16 0xfe4c1adb035340691a0caea190542c8d04fa6091360f83815708218d0352e05270066700443), 0, (decodePositions 16 0x1328423a00427f87c420f32a1e3342fc984685087500f0801570826fe03e4e06a5c08bc0024b), 0, ((Nat.shiftLeft 1 12290)), 0, (decodePositions 17 0x8d130f6181bb883534069160caea12d1c22220431807d4c0ef9816fc0209902c2604448035e00517), ((Nat.shiftLeft 1 3530)), (decodePositions 14 0x464587f260efd6192d42ec184c4608b420f8381ebf83d1b077cc09bf810e580e79), 0], [⟨(some 0), 796, 10, false, 316⟩, ⟨(some 1), 15191, 11, false, 969⟩, ⟨(some 2), 4134, 6, false, 1230⟩, ⟨(some 3), 4990, 10, false, 983⟩, ⟨(some 4), 1623, 0, true, 1427⟩, ⟨(some 5), 21163, 3, false, 933⟩, ⟨(some 6), 26231, 5, true, 6095⟩, ⟨(some 7), 6163, 0, false, 6163⟩, ⟨(some 8), 1343, 0, false, 1343⟩, ⟨(some 9), 32711, 8, false, 19367⟩], 0x141a006a60002000060e001cbba3004021d780065481800383008e0c0000062c⟩,
    0⟩,
  ⟨⟨798, 0, []⟩,
    ⟨798, rawLanesWithFallback 798 0 #v[((Nat.shiftLeft 1 10262) ||| (Nat.shiftLeft 1 13565)), ((Nat.shiftLeft 1 968) ||| (Nat.shiftLeft 1 1323)), (decodePositions 6 0x25a40090f00a5600f2001b900335), ((Nat.shiftLeft 1 4155) ||| (Nat.shiftLeft 1 14054)), ((Nat.shiftLeft 1 1323)), ((Nat.shiftLeft 1 794)), (decodePositions 4 0x9690025a00295803c8), ((Nat.shiftLeft 1 33614) ||| (Nat.shiftLeft 1 33982)), (decodePositions 5 0x84be102c41e654331481048), ((Nat.shiftLeft 1 26101) ||| (Nat.shiftLeft 1 34399)), ((Nat.shiftLeft 1 10275)), 0, (decodePositions 4 0x9690040e80295803c8), 0, ((Nat.shiftLeft 1 779) ||| (Nat.shiftLeft 1 4168) ||| (Nat.shiftLeft 1 31125)), ((Nat.shiftLeft 1 4083)), 0, ((Nat.shiftLeft 1 1323) ||| (Nat.shiftLeft 1 4083) ||| (Nat.shiftLeft 1 19272)), 0, 0, 0, ((Nat.shiftLeft 1 968) ||| (Nat.shiftLeft 1 1323)), ((Nat.shiftLeft 1 14054)), 0], [⟨(some 0), 785, 0, false, 785⟩, ⟨(some 1), 15198, 13, true, 961⟩, ⟨(some 3), 4926, 1, false, 961⟩, ⟨(some 6), 26238, 6, false, 2331⟩, ⟨(some 8), 1406, 0, false, 1406⟩, ⟨(some 9), 32718, 9, false, 2588⟩], 0x10400000000004800040180000080000800486008002420001000c04040600⟩,
    0⟩,
  ⟨⟨803, 0, []⟩,
    ⟨803, rawLanesWithFallback 803 0 #v[0, ((Nat.shiftLeft 1 4163)), ((Nat.shiftLeft 1 4163)), 0, ((Nat.shiftLeft 1 1565)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1565)), ((Nat.shiftLeft 1 797) ||| (Nat.shiftLeft 1 4163)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4163)), ((Nat.shiftLeft 1 1270)), 0, 0, 0, 0], [⟨(some 0), 783, 0, false, 783⟩, ⟨(some 7), 6197, 4, true, 1379⟩, ⟨(some 8), 1408, 0, false, 1408⟩], 0x48000000000000000202200000000000000000010000080100000⟩,
    0⟩,
  ⟨⟨810, 0, []⟩,
    ⟨810, rawLanesWithFallback 810 0 #v[0, (decodePositions 16 0xedc21ac7c33d183dc90771a09f8813ed8228302e5a0410c04c38061b00a7c00edc01c18034d), (decodePositions 19 0x1db84358f867a309eac0f7241dc6827e204fb608a0c0e5d0172d020860405c030d8053e0076e00ea401c18034d), 0, (decodePositions 19 0x1db84358f867a309eac13b881ee483b9e0771a09f8813ed81cba02e5a0410c04c38061b00a7c00edc01d480383), 0, (decodePositions 10 0x3b7086b1f0cf460f72413f10104300a7c00edc01c18034d), 0, 0, (decodePositions 4 0x112ea1ac7c33d1839fe), 0, (decodePositions 9 0x67a30a1860f7241dc683b4502e5a010f401d480383), (decodePositions 13 0x76e10cf4613b881ee483cb3039740410c04c38053e0076e00ea401c18034d), 0, 0, (decodePositions 6 0x44ba876e10a186072e8082180987), 0, ((Nat.shiftLeft 1 26531) ||| (Nat.shiftLeft 1 27423) ||| (Nat.shiftLeft 1 37159)), ((Nat.shiftLeft 1 15262) ||| (Nat.shiftLeft 1 15817)), 0, 0, ((Nat.shiftLeft 1 27423)), 0, ((Nat.shiftLeft 1 26531) ||| (Nat.shiftLeft 1 27423) ||| (Nat.shiftLeft 1 35189))], [⟨(some 2), 4194, 0, true, 1242⟩, ⟨(some 4), 1573, 0, true, 859⟩, ⟨(some 5), 21214, 2, true, 7142⟩, ⟨(some 7), 6214, 0, false, 6214⟩], 0x1000010000000500b00002c000000168250000140000001a0001680001a0b4000⟩,
    0⟩,
  ⟨⟨811, 0, []⟩,
    ⟨811, rawLanesWithFallback 811 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 36462)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36462)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3486)), 0, 0, 0, 0, 0, 0], [⟨(some 2), 4195, 0, true, 1357⟩, ⟨(some 9), 32731, 3, false, 1313⟩], 0x20000000000000008000000000000000000000800000000000⟩,
    0⟩
]

private theorem apcqiReplayRows10_12_checked : apcqiReplayRows10_12.all (fun row => row.checkFused mdmlmPhaseLayer9WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows10_12_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows10_12 c).Sound 10 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer9WithAPCQI_sound apcqiReplayRows10_12_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
