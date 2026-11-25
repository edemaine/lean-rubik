module

public import Rubik.OddHTMRoutedPhaseTraceFour
public import Rubik.OddHTMRoutedPhaseSparse

/-! Check a batch of saved corner rows at radius 5. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def fifthRows24 : List RecordedRow := [
  ⟨19896, (2 ^ 81375) ||| (2 ^ 89893) ||| (2 ^ 121695) ||| (2 ^ 122662), [0, 1]⟩,
  ⟨19912, (2 ^ 182403) ||| (2 ^ 201496) ||| (2 ^ 343683) ||| (2 ^ 361342), [0, 1]⟩,
  ⟨19926, (2 ^ 70067) ||| (2 ^ 116981) ||| (2 ^ 177461) ||| (2 ^ 291827), [2, 3, 4, 7]⟩,
  ⟨19941, decodePositions 8 0xe90d7ce2cf9899f1ca3742eae5dadb7ee36ba3, [2, 7]⟩,
  ⟨19946, decodePositions 8 0x9953b306ba6003cbb9374de0e5ae9c66a3703d, [3, 6]⟩,
  ⟨19962, decodePositions 12 0xdc5a7798f5b81d3700c6dda8d9994cbde90a9317d462ef3c5dd08b1f9, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨19971, decodePositions 8 0x72df4e3685ba823658b2ccc257d88a07993e4b, [4, 5]⟩,
  ⟨19978, (2 ^ 69310) ||| (2 ^ 270910) ||| (2 ^ 291070) ||| (2 ^ 452350), [2, 3, 4, 5]⟩,
  ⟨20020, decodePositions 21 0x6e5babf2f4d4981a437343cd6568ccac019436b1ca663158c5d658ba93175062e7ec5cd98b97b14c662900921e915a698dcd, [0, 1, 2, 4, 8, 9]⟩,
  ⟨20025, (2 ^ 48826) ||| (2 ^ 49628) ||| (2 ^ 49810) ||| (2 ^ 56986), [0, 1, 8, 9]⟩,
  ⟨20074, decodePositions 8 0x740a6e5aa9c9b2365374328c85a4cfddd9db77, [0, 1, 8, 9]⟩,
  ⟨20108, decodePositions 27 0x16a87ad43d5a878b2a0d2f0ea5e1ccbc38978632eb4a546349eb274226e33adbe8fb7a376f3dede5ddbc79b78db6f18ede315bbcbb75f06de4ed9441b121b6240, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨20143, (2 ^ 70114) ||| (2 ^ 271714) ||| (2 ^ 291874) ||| (2 ^ 453154), [2, 3, 4, 7]⟩,
  ⟨20152, decodePositions 8 0x76118eac29d0a1b660360786bd98d75cdac883, [2, 7]⟩,
  ⟨20164, decodePositions 6 0x2e248589a4118ec227403ff304ee4, [0, 1]⟩,
  ⟨20169, (2 ^ 217398), [1]⟩,
  ⟨20179, (2 ^ 7668) ||| (2 ^ 15126) ||| (2 ^ 75606) ||| (2 ^ 168948), [2, 7]⟩,
  ⟨20194, (2 ^ 15156) ||| (2 ^ 17311) ||| (2 ^ 299551) ||| (2 ^ 398196), [4, 5]⟩,
  ⟨20197, (2 ^ 15451) ||| (2 ^ 17688) ||| (2 ^ 118488) ||| (2 ^ 458971), [3, 6]⟩,
  ⟨20215, decodePositions 8 0xb8a7d71302defadbb0d2fa8a5e368bb5f17640, [0, 1, 8, 9]⟩,
  ⟨20258, (2 ^ 131446) ||| (2 ^ 131456) ||| (2 ^ 136472) ||| (2 ^ 138994), [1, 8, 9]⟩,
  ⟨20267, decodePositions 6 0x1fa1d3ed312f2325dfa81f0b03c32, [0, 1, 2]⟩,
  ⟨20271, decodePositions 8 0xba06373b26e2d95c5031d8623ac146fe68db96, [3, 6]⟩,
  ⟨20274, decodePositions 8 0xdff45826a953b512762089fa0eca418ae82799, [0, 1, 2, 4, 8, 9]⟩,
  ⟨20304, (2 ^ 5244) ||| (2 ^ 15127) ||| (2 ^ 388284) ||| (2 ^ 458647), [4, 5]⟩,
  ⟨20312, decodePositions 8 0x6a166856d10ad7928291156422aa01e9983be9, [0, 1]⟩,
  ⟨20326, (2 ^ 304063) ||| (2 ^ 318067) ||| (2 ^ 371917) ||| (2 ^ 378217), [0, 1]⟩,
  ⟨20331, decodePositions 8 0xb03cb5e02eb275d64a5115382296c40aa87786, [0, 1, 8, 9]⟩,
  ⟨20338, (2 ^ 228141) ||| (2 ^ 229193) ||| (2 ^ 375529) ||| (2 ^ 378019), [8, 9]⟩,
  ⟨20354, decodePositions 8 0x1bdd43655c6ca28b7881152e22a143b7a86d16, [2, 7]⟩,
  ⟨20363, decodePositions 6 0x29829528266afa44c248222903c26, [2, 3, 4, 5]⟩,
  ⟨20367, decodePositions 8 0xd20c1a2ed3458068ac0b8be77169ad21059e80, [4, 5]⟩,
  ⟨20370, (2 ^ 290006) ||| (2 ^ 390806), [3, 7]⟩,
  ⟨20386, (2 ^ 460099), [7]⟩,
  ⟨20388, (2 ^ 15356) ||| (2 ^ 17990) ||| (2 ^ 179270) ||| (2 ^ 277436), [3, 6]⟩,
  ⟨20411, (2 ^ 279486) ||| (2 ^ 398389), [4, 5]⟩,
  ⟨20412, (2 ^ 15246), [3]⟩,
  ⟨20430, (2 ^ 15991) ||| (2 ^ 76471) ||| (2 ^ 398161), [3, 6]⟩,
  ⟨20442, (2 ^ 15271) ||| (2 ^ 75751) ||| (2 ^ 209184), [2, 7]⟩,
  ⟨20477, (2 ^ 33108) ||| (2 ^ 35420) ||| (2 ^ 429647) ||| (2 ^ 430895), [8, 9]⟩,
  ⟨20479, (2 ^ 15445) ||| (2 ^ 16700) ||| (2 ^ 398485), [2, 7]⟩,
  ⟨20485, decodePositions 8 0xe003949e728f4a3ec9a7d92cf8e69f1cb2a894, [8, 9]⟩,
  ⟨20497, (2 ^ 5150) ||| (2 ^ 15296) ||| (2 ^ 297536) ||| (2 ^ 388190), [4, 5]⟩,
  ⟨20500, (2 ^ 365437) ||| (2 ^ 378061), [0, 1]⟩,
  ⟨20505, decodePositions 5 0x48ba86a150991a01e9403b4d, [0, 1]⟩,
  ⟨20570, decodePositions 8 0x19f5231c1463638c5ec11462228a840748772c, [0, 1, 8, 9]⟩,
  ⟨20606, decodePositions 8 0xb8ad571592df4f5bbcc1c0ac36ac86ab20d54b, [0, 1, 8, 9]⟩,
  ⟨20611, (2 ^ 183148) ||| (2 ^ 197010) ||| (2 ^ 251198) ||| (2 ^ 257306), [0, 1]⟩,
  ⟨20645, decodePositions 8 0xb754d6ea0ad908d9e5c1165a22c403ba88639c, [4, 5]⟩,
  ⟨20648, (2 ^ 218468), [2]⟩,
  ⟨20653, (2 ^ 75920) ||| (2 ^ 217040), [3, 5]⟩,
  ⟨20662, decodePositions 8 0xb8b017152ed8295a7e21241a24290456008a8b, [2, 7]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows24_checked : fifthRows24.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows24_sound : ∀ c, RowSound 5 c (savedLayer fifthRows24 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows24_checked

def fifthRows25 : List RecordedRow := [
  ⟨20671, (2 ^ 76675) ||| (2 ^ 217058) ||| (2 ^ 298435) ||| (2 ^ 398498), [3, 6]⟩,
  ⟨20683, (2 ^ 7862) ||| (2 ^ 15187) ||| (2 ^ 75667) ||| (2 ^ 458707), [2, 7]⟩,
  ⟨20722, (2 ^ 15446) ||| (2 ^ 17359) ||| (2 ^ 116246), [4, 5]⟩,
  ⟨20724, (2 ^ 116252) ||| (2 ^ 458972), [8]⟩,
  ⟨20735, (2 ^ 32940) ||| (2 ^ 35612) ||| (2 ^ 194220) ||| (2 ^ 197791), [8, 9]⟩,
  ⟨20759, decodePositions 8 0xb8bdb71742df5b5bb6c5f88abef457cfb2f6ac, [0, 1, 8, 9]⟩,
  ⟨20763, decodePositions 8 0xba19371cdae2c05c54b1158022a2c402d07700, [0, 1, 8, 9]⟩,
  ⟨20785, (2 ^ 173966) ||| (2 ^ 274766), [9]⟩,
  ⟨20795, (2 ^ 15218) ||| (2 ^ 16675) ||| (2 ^ 298915) ||| (2 ^ 398258), [2, 7]⟩,
  ⟨20801, (2 ^ 32846) ||| (2 ^ 35515) ||| (2 ^ 464507) ||| (2 ^ 479035), [8, 9]⟩,
  ⟨20841, (2 ^ 15182) ||| (2 ^ 16040) ||| (2 ^ 76520) ||| (2 ^ 398222), [3, 6]⟩,
  ⟨20851, (2 ^ 15188) ||| (2 ^ 388106), [4, 5]⟩,
  ⟨20861, decodePositions 8 0xd6825aa8e3502a6a04a127f8228f4451007679, [3, 6]⟩,
  ⟨20864, decodePositions 11 0x185ca709b7e0d27c18db8295f04cee0051be75a4a4501e6a03c19, [0, 1, 3, 8, 9]⟩,
  ⟨20869, decodePositions 8 0xc3af94c4f293b03f6427d8bcf8a99ec61127a0, [2, 4, 6, 8, 9]⟩,
  ⟨20878, (2 ^ 235901) ||| (2 ^ 236024) ||| (2 ^ 237332) ||| (2 ^ 238773), [0, 1, 8, 9]⟩,
  ⟨20908, (2 ^ 116611) ||| (2 ^ 277891), [3, 5]⟩,
  ⟨20913, decodePositions 10 0x3a729f3dbce5e21c4d9d3283a64a3427267629c1ee383d63, [0, 2, 4, 5, 7]⟩,
  ⟨20929, (2 ^ 71392) ||| (2 ^ 116635) ||| (2 ^ 177115) ||| (2 ^ 293152), [2, 3, 4, 5]⟩,
  ⟨20945, decodePositions 8 0xebf9fd613f9ef07309075d9eea35dd3a7ba01b, [4, 5]⟩,
  ⟨20976, (2 ^ 30658) ||| (2 ^ 33176) ||| (2 ^ 35660) ||| (2 ^ 35674), [0, 8, 9]⟩,
  ⟨20983, decodePositions 8 0xeacf9d3dd70dbeb02d76035e4a4ac219e83ceb, [0, 1, 2, 3, 6]⟩,
  ⟨20992, decodePositions 8 0x9cab939482703ecdb92753d6ea20dcfed39f2b, [3, 6]⟩,
  ⟨20996, decodePositions 18 0x3808660b18a511947b61546c26c4b4d872998813137a62604b86e962cd2c51a4ed549d9090a6120ef928cc, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨21006, (2 ^ 15679) ||| (2 ^ 16924) ||| (2 ^ 217279) ||| (2 ^ 299164), [3, 6]⟩,
  ⟨21067, decodePositions 8 0xdcd617e9c2385843d0a6a194a60c0e3851298a, [2, 4, 5, 7]⟩,
  ⟨21073, decodePositions 8 0xd661bacb0f54e1e9fed43c7a85191009fa00f9, [0, 1, 8, 9]⟩,
  ⟨21089, (2 ^ 53335) ||| (2 ^ 55819) ||| (2 ^ 306281) ||| (2 ^ 307293), [8, 9]⟩,
  ⟨21104, decodePositions 10 0x3a74873debe5c3fc750359a76a932d40d7a427c1ee103d61, [0, 2, 4, 5, 8]⟩,
  ⟨21118, decodePositions 6 0x21e92264a44628071c901eb200a00, [2, 3, 4, 5]⟩,
  ⟨21128, decodePositions 11 0x1d3bc39f43f3528e5c87854c2947c528f07dbe4f9349a83c08bb6, [0, 2, 3, 5, 8]⟩,
  ⟨21142, decodePositions 16 0xc2a6d1c1a19ab4297e84c86c924a0fd371fa693f4ce7e994e35b129361177222ee045db88bb0, [3, 4, 7]⟩,
  ⟨21172, (2 ^ 124599) ||| (2 ^ 125674) ||| (2 ^ 356034) ||| (2 ^ 358338), [8, 9]⟩,
  ⟨21177, decodePositions 6 0x380c12aa022f0085dff0b78216efc, [8, 9]⟩,
  ⟨21179, decodePositions 5 0x6c52ca52053b2b1a841227ec, [4, 5]⟩,
  ⟨21202, (2 ^ 438901) ||| (2 ^ 440811) ||| (2 ^ 479081) ||| (2 ^ 481131), [0, 1]⟩,
  ⟨21211, (2 ^ 128657) ||| (2 ^ 136230) ||| (2 ^ 181933) ||| (2 ^ 196710), [0, 1]⟩,
  ⟨21296, decodePositions 6 0x380f152962a3eb471c881eb10335a, [8, 9]⟩,
  ⟨21310, (2 ^ 129280) ||| (2 ^ 132865) ||| (2 ^ 193345) ||| (2 ^ 194586), [8, 9]⟩,
  ⟨21314, decodePositions 12 0x9911b3222663cccc01985612d41dce35b917891b4ee369c46d238b8b1, [3, 4, 7]⟩,
  ⟨21319, (2 ^ 2801) ||| (2 ^ 15812) ||| (2 ^ 177092) ||| (2 ^ 446321), [4, 5]⟩,
  ⟨21328, (2 ^ 141401) ||| (2 ^ 156834) ||| (2 ^ 176994) ||| (2 ^ 443801), [4, 5]⟩,
  ⟨21330, decodePositions 14 0x39f44f3859e6a53cb07773acc3c8760566c06dd76f4adfc15658e6b2641e63822d9, [2, 5]⟩,
  ⟨21367, (2 ^ 77741) ||| (2 ^ 217386) ||| (2 ^ 299501) ||| (2 ^ 398826), [3, 6]⟩,
  ⟨21374, (2 ^ 2825) ||| (2 ^ 15486) ||| (2 ^ 63305) ||| (2 ^ 446345), [4, 5]⟩,
  ⟨21392, (2 ^ 136323) ||| (2 ^ 137468) ||| (2 ^ 479043) ||| (2 ^ 480221), [0, 1]⟩,
  ⟨21397, (2 ^ 126303) ||| (2 ^ 136412) ||| (2 ^ 469023) ||| (2 ^ 479491), [0, 1]⟩,
  ⟨21404, decodePositions 8 0xe022fb9dc6458bc7171878af08ac4946b90f31, [2, 4, 5, 7]⟩,
  ⟨21432, decodePositions 8 0x43b76853410088a005b1a13e31c9863088c55b, [0, 1, 8, 9]⟩,
  ⟨21449, (2 ^ 156620), [4]⟩,
  ⟨21461, (2 ^ 116336) ||| (2 ^ 176816) ||| (2 ^ 217136) ||| (2 ^ 398576), [2, 3, 4, 5]⟩,
  ⟨21469, decodePositions 8 0xe7d43ca07f92d8724cd1c5763674064708b25f, [4, 5]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows25_checked : fifthRows25.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows25_sound : ∀ c, RowSound 5 c (savedLayer fifthRows25 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows25_checked

def fifthRows26 : List RecordedRow := [
  ⟨21481, decodePositions 8 0xb9dd371caee378dc53e43bd2850f900282002d, [0, 1, 8, 9]⟩,
  ⟨21507, decodePositions 5 0x529c3a3df90caf1547e032fc, [8, 9]⟩,
  ⟨21514, (2 ^ 121719) ||| (2 ^ 137192) ||| (2 ^ 464439) ||| (2 ^ 479491), [8, 9]⟩,
  ⟨21551, (2 ^ 217148) ||| (2 ^ 446152), [4, 5]⟩,
  ⟨21559, (2 ^ 15632) ||| (2 ^ 16985) ||| (2 ^ 217232) ||| (2 ^ 299225), [3, 6]⟩,
  ⟨21580, decodePositions 21 0x70c5be189bc0d8b813ff0090dff45be2b779776f2ecddea1bbb97776d6ec08dbf69b6e8b6dd035048565909902128cc11698, [0, 1, 4, 5, 8, 9]⟩,
  ⟨21585, decodePositions 10 0x3ab2bf3617a518d4a308c0d2177c02dc2822e201e6303cc2, [2, 3, 6, 7, 8]⟩,
  ⟨21588, (2 ^ 136172) ||| (2 ^ 138675) ||| (2 ^ 439105) ||| (2 ^ 441673), [0, 1]⟩,
  ⟨21599, (2 ^ 316514) ||| (2 ^ 319432) ||| (2 ^ 375859) ||| (2 ^ 378415), [8, 9]⟩,
  ⟨21600, decodePositions 6 0x10cfb202263ffc076230627009d8c, [0, 1]⟩,
  ⟨21620, (2 ^ 218358) ||| (2 ^ 298998), [1]⟩,
  ⟨21638, decodePositions 14 0x382f5c491956ed69c2653455a1d33433d8846cd031a9d319135d226068422687e9c, [0, 1, 3, 6, 8, 9]⟩,
  ⟨21643, (2 ^ 48057) ||| (2 ^ 59097) ||| (2 ^ 302983) ||| (2 ^ 319147), [0, 1]⟩,
  ⟨21677, decodePositions 22 0x37a44e19c4920089a3112ba49cb4425a124ae6895cc1276224dae4988c930d125f324956476cc8e4891b4a2355c4253c829510131, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨21685, (2 ^ 224864) ||| (2 ^ 226072) ||| (2 ^ 226214) ||| (2 ^ 238532), [0, 1, 8, 9]⟩,
  ⟨21702, (2 ^ 16616) ||| (2 ^ 16962) ||| (2 ^ 77442) ||| (2 ^ 218216), [4, 5]⟩,
  ⟨21708, (2 ^ 42897) ||| (2 ^ 58029), [0, 1]⟩,
  ⟨21719, decodePositions 6 0x2480e3551c4d1b88c54420ce00a11, [0, 1]⟩,
  ⟨21750, decodePositions 11 0x1afe475ba8eb749d5e1ba9b253419a67f3432de78d8c2079840b3, [0, 3, 6, 8]⟩,
  ⟨21765, decodePositions 8 0xd8abed50dd3317a5c27485ae9067ce53b8ed1f, [0, 1, 2, 4, 8, 9]⟩,
  ⟨21772, decodePositions 21 0x6f5b6c12ecd7d5daf15b5e226bc26d72d5ac45b55276a794d4b39a1c2b421268420cec29976d32e1f6501e9a03d2c3b1ca8f, [0, 1, 2, 4, 8, 9]⟩,
  ⟨21777, (2 ^ 43522) ||| (2 ^ 52918) ||| (2 ^ 53338) ||| (2 ^ 55820), [0, 1, 8, 9]⟩,
  ⟨21792, decodePositions 8 0x428968030100589ece71bdec37ba06ca58b1e7, [2, 7]⟩,
  ⟨21799, decodePositions 5 0x61b74a5e694b84e48da04334, [2, 3, 4, 5]⟩,
  ⟨21808, decodePositions 8 0xd266da4b03479be8997748a6e9019bddbb7617, [4, 5]⟩,
  ⟨21812, (2 ^ 9212) ||| (2 ^ 16758) ||| (2 ^ 291452) ||| (2 ^ 392252), [2, 3, 7]⟩,
  ⟨21888, decodePositions 6 0x1d1c337b064338c7c518f3489d905, [0, 1]⟩,
  ⟨21908, (2 ^ 60613) ||| (2 ^ 383173), [0]⟩,
  ⟨21910, (2 ^ 77190) ||| (2 ^ 210630) ||| (2 ^ 331590) ||| (2 ^ 339270), [2, 7]⟩,
  ⟨21938, decodePositions 8 0x9b4873451666a5ca92a74784df7d5be3cb76fc, [0, 1, 8, 9]⟩,
  ⟨21943, decodePositions 15 0x1adc6f5b56eaf38d4d37a01270cced2d5fa5abb23f75aa6fa193a3b2644b67c20af8415d, [0, 2, 3, 4, 6, 8]⟩,
  ⟨21952, decodePositions 8 0xe1d018890247f0441206a9c0b0000e59013640, [0, 1, 2, 4]⟩,
  ⟨21954, decodePositions 8 0xb949d669b6cc96d95cc1b23634074675b8b1da, [0, 1, 8, 9]⟩,
  ⟨21979, (2 ^ 77106) ||| (2 ^ 170394), [2, 7]⟩,
  ⟨21992, decodePositions 8 0x746dcdf721be04376754335c858acf9241e4b7, [0, 1, 8, 9]⟩,
  ⟨22013, decodePositions 8 0xdeab90c2715baf2689e4b03872c7820af030dc, [0, 1, 2, 4]⟩,
  ⟨22014, decodePositions 8 0x6a86c99fd91912219724218878cd8ecc60f724, [0, 1]⟩,
  ⟨22021, decodePositions 20 0xc44d94d8b296f7498ac920dcebb0dd61f3a39e72120d55b938b62692e26cd84b8b870e40d6fc1a834339702516041ee, [0, 1, 2, 6, 8, 9]⟩,
  ⟨22029, decodePositions 8 0x6a8e43b53047bb087400b34813e7820790010c, [0, 1]⟩,
  ⟨22089, decodePositions 14 0x3a7a674c32e5b79ad9c35759676f873664e4bc10c981d9b82ee185cfc8aabe0d672, [0, 2, 4, 5, 7, 8, 9]⟩,
  ⟨22104, decodePositions 8 0x434c88512cf6739e8ec1b29633d3467090b1e7, [0, 1, 8, 9]⟩,
  ⟨22125, (2 ^ 150428), [7]⟩,
  ⟨22135, (2 ^ 2878) ||| (2 ^ 16892) ||| (2 ^ 63358) ||| (2 ^ 158012), [0, 1]⟩,
  ⟨22144, (2 ^ 229184) ||| (2 ^ 238652), [0, 1]⟩,
  ⟨22158, (2 ^ 16687) ||| (2 ^ 17249) ||| (2 ^ 177967), [4, 5]⟩,
  ⟨22207, (2 ^ 218240) ||| (2 ^ 460678), [4, 5]⟩,
  ⟨22221, decodePositions 8 0xd527da98d34849e897c7467edf44dbded375fc, [0, 1, 8, 9]⟩,
  ⟨22260, decodePositions 15 0x1c3c1b618bec045d5801a9856bf5957bcbae6cb5a05a20662c0864e38c9a130e566136c6, [0, 1, 3, 6, 8, 9]⟩,
  ⟨22271, (2 ^ 227384) ||| (2 ^ 238412) ||| (2 ^ 366298) ||| (2 ^ 381958), [0, 1]⟩,
  ⟨22283, decodePositions 10 0x3600ceb7817e3e89a0c533fc219353c670766342078840b8, [0, 2, 3, 6]⟩,
  ⟨22287, decodePositions 17 0x6cf38cd17f9a2e73117e601fcb0c795e071f60e3e8fc7cbf8f9671761e2d976a8e872ad07b7c040f4, [0, 1, 2, 4, 8, 9]⟩,
  ⟨22315, decodePositions 8 0xd4f71a988f43e5e81391b1d433de066f18b189, [0, 1, 8, 9]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows26_checked : fifthRows26.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows26_sound : ∀ c, RowSound 5 c (savedLayer fifthRows26 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows26_checked

def fifthRows27 : List RecordedRow := [
  ⟨22325, (2 ^ 4689) ||| (2 ^ 16374) ||| (2 ^ 117174) ||| (2 ^ 266769), [4, 5]⟩,
  ⟨22326, (2 ^ 162) ||| (2 ^ 14762), [0, 8]⟩,
  ⟨22333, (2 ^ 16518) ||| (2 ^ 17649) ||| (2 ^ 178929) ||| (2 ^ 460038), [4, 5]⟩,
  ⟨22341, decodePositions 9 0x695f8d2b3fa55413365255a80fac8164d01fc502e68, [3, 5, 6, 8]⟩,
  ⟨22362, (2 ^ 7572) ||| (2 ^ 16231) ||| (2 ^ 168852) ||| (2 ^ 278311), [3, 6]⟩,
  ⟨22371, decodePositions 12 0xda21d03138e2779c3a3387346c564d2ab9a2e933c24634c81fad00c8e, [0, 1, 3, 4, 8, 9]⟩,
  ⟨22378, decodePositions 11 0x14ad728d463f05a5ff9cbfc816cac2d14e2e9bc5a6381fae02e8c, [0, 3, 6, 9]⟩,
  ⟨22401, (2 ^ 96480) ||| (2 ^ 97194) ||| (2 ^ 439200) ||| (2 ^ 439880), [0, 1]⟩,
  ⟨22415, (2 ^ 21252) ||| (2 ^ 36392) ||| (2 ^ 182532) ||| (2 ^ 197791), [0, 1]⟩,
  ⟨22420, (2 ^ 3282) ||| (2 ^ 16256) ||| (2 ^ 117056) ||| (2 ^ 446802), [3, 6]⟩,
  ⟨22435, (2 ^ 174053), [2]⟩,
  ⟨22476, (2 ^ 179123) ||| (2 ^ 298627), [4, 5]⟩,
  ⟨22488, (2 ^ 165244) ||| (2 ^ 447484), [2, 4]⟩,
  ⟨22508, decodePositions 8 0xa581d46d0533a7256812b61456af82f1e04f90, [0, 2, 4, 5, 7, 8]⟩,
  ⟨22516, (2 ^ 65386) ||| (2 ^ 117212), [4, 5]⟩,
  ⟨22531, (2 ^ 7694) ||| (2 ^ 16410) ||| (2 ^ 168974) ||| (2 ^ 278490), [3, 6]⟩,
  ⟨22538, decodePositions 8 0xea537d0af78229ad9595a29aa08a41fe980c29, [8, 9]⟩,
  ⟨22552, decodePositions 13 0x70512d81c9b023f401c52c92a369d0bc3952a71ca52132a413d98204902f4e, [2, 4, 5, 7, 8, 9]⟩,
  ⟨22554, decodePositions 7 0x105165e2febbd292f5a65a6341fad81499, [8, 9]⟩,
  ⟨22574, decodePositions 8 0xa5790ff109f02d30f9f61f06b8cdd52ac1c988, [0, 3, 6, 8, 9]⟩,
  ⟨22579, decodePositions 7 0x1b8bdcfba79f6f611d101f8601fe301e77, [2, 6, 8, 9]⟩,
  ⟨22584, (2 ^ 117151) ||| (2 ^ 278431), [2, 4]⟩,
  ⟨22604, decodePositions 10 0x17afdae4875c84eb136d338f256b10fff613b6c1fef02f71, [0, 2, 4, 5, 7]⟩,
  ⟨22633, decodePositions 12 0xe08a90fe515897ab06755fc6a766548cba8f29514a4a29401fea014ff, [0, 1, 3, 4, 8, 9]⟩,
  ⟨22649, decodePositions 10 0x295e951b7e5fd7eb439d0c2a1760c2ec085a9f01fe902f7e, [2, 3, 6, 9]⟩,
  ⟨22661, decodePositions 10 0x346b7e8cb2d1915a316d84f7adc6f5b6b6b3b4c1ffb82f8a, [0, 2, 4, 5, 8]⟩,
  ⟨22669, decodePositions 6 0x21fdc26c6f4ce70726e0229783ff8, [2, 3, 4, 5]⟩,
  ⟨22682, (2 ^ 164406) ||| (2 ^ 265206), [9]⟩,
  ⟨22698, (2 ^ 23286) ||| (2 ^ 36547) ||| (2 ^ 89668) ||| (2 ^ 97027), [8, 9]⟩,
  ⟨22709, decodePositions 16 0xde79b1014d7fb6aff655fe48bd1b56cba2a54d4cfa695a34e529975ab2e9fc51d08204982f4d, [0, 2, 3, 4, 6, 9]⟩,
  ⟨22710, decodePositions 9 0x68d45d1a83a34f74694bf04f548d281c94f1aa9c94b, [0, 2, 5, 8]⟩,
  ⟨22717, decodePositions 6 0x29619d1bad4cee695bb4201982fad, [2, 4, 8, 9]⟩,
  ⟨22725, decodePositions 8 0xab56b56acead58d5a9d5494a7243c3e9484fbd, [0, 4, 7, 8]⟩,
  ⟨22732, (2 ^ 4954) ||| (2 ^ 16231) ||| (2 ^ 117031) ||| (2 ^ 217831), [4, 5]⟩,
  ⟨22755, (2 ^ 3524) ||| (2 ^ 16555) ||| (2 ^ 117355) ||| (2 ^ 447044), [3, 6]⟩,
  ⟨22777, (2 ^ 4253) ||| (2 ^ 16315) ||| (2 ^ 117115) ||| (2 ^ 286493), [2, 7]⟩,
  ⟨22803, (2 ^ 4301) ||| (2 ^ 16506) ||| (2 ^ 117306) ||| (2 ^ 399546), [2, 7]⟩,
  ⟨22823, (2 ^ 25320) ||| (2 ^ 36668) ||| (2 ^ 186600) ||| (2 ^ 190409), [8, 9]⟩,
  ⟨22825, (2 ^ 12917) ||| (2 ^ 16555) ||| (2 ^ 174197) ||| (2 ^ 214517), [2, 7]⟩,
  ⟨22853, decodePositions 6 0x36b872888e4cf908e73820440128e, [2, 3, 4, 5]⟩,
  ⟨22861, decodePositions 10 0x346b668d10d1971a32c29643d1bba2a558547e0204382fba, [2, 4, 5, 7, 8]⟩,
  ⟨22874, (2 ^ 117127) ||| (2 ^ 177607) ||| (2 ^ 265649) ||| (2 ^ 447089), [3, 6]⟩,
  ⟨22888, decodePositions 18 0x358076b00cd5ed79d97ee1e75c3cc7391ce72317f8e2ff0e5fe18b6430baae1754e29e9822430443584f5f, [0, 1, 2, 4, 5, 7, 9]⟩,
  ⟨22890, (2 ^ 108689) ||| (2 ^ 169169) ||| (2 ^ 278359) ||| (2 ^ 459799), [3, 6]⟩,
  ⟨22958, (2 ^ 186554) ||| (2 ^ 192564) ||| (2 ^ 434484) ||| (2 ^ 441791), [8, 9]⟩,
  ⟨22963, decodePositions 6 0x3821dd2bbb9fff4725ec1fdd813fa, [8, 9]⟩,
  ⟨22969, decodePositions 6 0x341d868357af4ad5a6281fcc00d96, [2, 8, 9]⟩,
  ⟨22985, decodePositions 10 0x3af9775e80ebbf9c8359526521818392ac61770b4e402eca, [0, 3, 4, 6, 8, 9]⟩,
  ⟨22997, (2 ^ 4025) ||| (2 ^ 16352) ||| (2 ^ 117152) ||| (2 ^ 266105), [2, 7]⟩,
  ⟨22998, decodePositions 7 0x199d2330cbe60b3cac15955b31f67e3e22, [0, 5, 8]⟩,
  ⟨23005, (2 ^ 12665) ||| (2 ^ 16400) ||| (2 ^ 173945) ||| (2 ^ 459920), [2, 7]⟩,
  ⟨23013, decodePositions 9 0x68d28d19ce99a412af307d2a0b27813d781fa802ea6, [0, 3, 6, 7]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows27_checked : fifthRows27.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows27_sound : ∀ c, RowSound 5 c (savedLayer fifthRows27 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows27_checked

def fifthRows28 : List RecordedRow := [
  ⟨23019, decodePositions 6 0x295d14f7a8816d0a06a01fd100ba8, [8, 9]⟩,
  ⟨23026, (2 ^ 93963) ||| (2 ^ 96930) ||| (2 ^ 436683) ||| (2 ^ 439532), [8, 9]⟩,
  ⟨23028, (2 ^ 16292) ||| (2 ^ 17795) ||| (2 ^ 179075), [4]⟩,
  ⟨23071, decodePositions 8 0xeae67d3def9c99f160330e4c5e458a69c948d1, [3, 6]⟩,
  ⟨23080, decodePositions 11 0x18919a70f9ce1379bc97335f621d9930331d5a43a6a473680d5e0, [0, 1, 2, 4, 6, 8, 9]⟩,
  ⟨23111, decodePositions 8 0x605debf4496c5cacbd41aba430a085f088a494, [0, 1, 8, 9]⟩,
  ⟨23112, decodePositions 24 0xba5cd7350ee53a5c9e4b92a9724c2e48c5bf31b705d6e0b2dc15db829b69996cac2d74e5a4881d2ec373446e678da76199bc32fe865420bf6a, [0, 1, 3, 5, 6, 8, 9]⟩,
  ⟨23132, decodePositions 21 0x702728e738a6c7095c712b8c254604921c904191c192364c46b48828f104012079e40f0881e0100f21e7d43c0481ef90251c, [0, 1, 2, 7, 8, 9]⟩,
  ⟨23145, decodePositions 8 0xea87fd3a6797057161c1abf02e128574c8a05c, [0, 1, 8, 9]⟩,
  ⟨23161, decodePositions 32 0xbac0f74e0ae5705ca08b93b5726cee4d8dc743b726d6e4d2dc86db8afb6fab6d27ad644da5241c38e378746edb0ddb41babe372b06b800d41519cc4334cc66988ccca1993031cc4617d8b6b6, [0, 1, 2, 4, 5, 7, 8, 9]⟩,
  ⟨23168, decodePositions 8 0xea985d3cb397297171c7dc64fa7e9e1763bd1c, [0, 1, 8, 9]⟩,
  ⟨23177, decodePositions 8 0xe118f4e21e9823c44075850e7591c264384447, [3, 6]⟩,
  ⟨23182, decodePositions 8 0x606e4bf5696ca62ccd42fbe85ef38afd715c64, [0, 1, 8, 9]⟩,
  ⟨23187, (2 ^ 76315) ||| (2 ^ 107850) ||| (2 ^ 168330) ||| (2 ^ 298075), [2, 3, 4, 5]⟩,
  ⟨23194, decodePositions 8 0xebe9fd446fa7b7f1907bab1f6942acd4458f47, [4, 5]⟩,
  ⟨23289, decodePositions 8 0xea8ddd3b239741f1695b955d71d6ae284595f5, [0, 1, 8, 9]⟩,
  ⟨23330, decodePositions 12 0xe02eee1b8dbea5b7d466f512cba1d4883929371b7d6369e06d398c739, [3, 4, 7]⟩,
  ⟨23335, decodePositions 8 0xc237d4b57a92bf48fde699fc4b67820af0397e, [2, 4, 8, 9]⟩,
  ⟨23344, decodePositions 16 0xebfedd74ebaba97549ee1131893e2494c443d86c070c45c9846b2fe3e5eb34b0ae0eb3c13058, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨23346, decodePositions 12 0xe05d77f38ed7125ae1fb56cb6921e6dd7cdbaa9b46f322164675a9aa3, [2, 3, 5]⟩,
  ⟨23407, decodePositions 8 0x7eb64fd105e6753c77162426c06ad71b9acd23, [3, 6]⟩,
  ⟨23416, decodePositions 12 0xe12658964ee71adcd72b95d96e9f1d7cbbae677597ae6d4ceb89930f2, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨23462, decodePositions 8 0x611f6bdbad74e1acc331c376382306ddd0cfab, [2, 7]⟩,
  ⟨23467, (2 ^ 211075) ||| (2 ^ 278010) ||| (2 ^ 392515) ||| (2 ^ 459450), [2, 3, 4, 7]⟩,
  ⟨23484, decodePositions 21 0x6113b88288ade855b5bab6b1567feac25d57d9aaf1f55e32ab9ad540baa65154a14a91b94823a8abf4fbce4b71020c2038fb, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨23495, (2 ^ 472184) ||| (2 ^ 473252) ||| (2 ^ 480452) ||| (2 ^ 480872), [0, 1, 8]⟩,
  ⟨23504, (2 ^ 76016) ||| (2 ^ 277616) ||| (2 ^ 297776) ||| (2 ^ 459056), [2, 3, 4, 5]⟩,
  ⟨23518, decodePositions 8 0xb83f170202d22bd90af6158ec1b4d6fcbacbef, [4, 5]⟩,
  ⟨23543, decodePositions 8 0xb999b72d92e3ef59da86063cbf62d6c742cc4d, [0, 1, 8, 9]⟩,
  ⟨23552, decodePositions 8 0xea3b7d3d0fa5f9f1c1b1bec83706c6cc18adec, [2, 7]⟩,
  ⟨23566, (2 ^ 110468) ||| (2 ^ 170948) ||| (2 ^ 392708), [2, 3, 4]⟩,
  ⟨23616, decodePositions 48 0xeaa61d4f5ba1f974294ba76572dc2e50b5ca14b93db7263ee425dc270b74656e4f6dc6b5b8d4b70ff6d3e6d2c1da25161de4c15517ed82f41644564864510499207d41cf6437dc06f0b0de141bbda3763c6e258d67019c64334f4666b0ccd4198fe323e45cc18b6511216023d5843d807e16, [0, 1, 2, 4, 5, 7, 8, 9]⟩,
  ⟨23640, decodePositions 24 0xb9a0d7251ae4795bef4b6fe36dfbed99f5ae221d366374386e860dd0b1ba1236fb06d240d60419b2c33410663a0cc501987032b04602e0b5d0, [0, 1, 3, 6, 7, 8, 9]⟩,
  ⟨23660, decodePositions 21 0x70148c42d3863df0c3f6179ac28a581abb03566029abe6e97cb1ef7cfdef71bdec57bd82f6495dbb26a090a44d81e6401b36, [0, 1, 4, 5, 8, 9]⟩,
  ⟨23668, decodePositions 21 0x71057e1e27c36d7831ff0639e0c4fc132b81e77009fdf9cbbf31f7e60ef8b3dbfe7b2cbf6417e10dc384b84b43c20678389c, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨23673, (2 ^ 184592) ||| (2 ^ 185984) ||| (2 ^ 195932) ||| (2 ^ 197012), [0, 1, 9]⟩,
  ⟨23722, (2 ^ 54835) ||| (2 ^ 56959), [8, 9]⟩,
  ⟨23726, (2 ^ 377419) ||| (2 ^ 379795), [8, 9]⟩,
  ⟨23771, decodePositions 8 0xd8617ae98b55fa6a352c3792d5d084942859f1, [0, 1, 3, 6, 8]⟩,
  ⟨23775, decodePositions 6 0x367d89cd4612504249242cf705019, [0, 1, 2, 4]⟩,
  ⟨23790, (2 ^ 96525) ||| (2 ^ 98046) ||| (2 ^ 138127) ||| (2 ^ 138366), [0, 1]⟩,
  ⟨23801, (2 ^ 24897) ||| (2 ^ 37475) ||| (2 ^ 471187) ||| (2 ^ 480995), [0, 1]⟩,
  ⟨23816, decodePositions 14 0x30734484a87ce80f9c95f374be6c86ae6c5ff88bf7917eb92fd5a4bfd821db03628, [0, 1, 3, 6, 8, 9]⟩,
  ⟨23830, (2 ^ 89265) ||| (2 ^ 97974) ||| (2 ^ 184465) ||| (2 ^ 195304), [8, 9]⟩,
  ⟨23839, (2 ^ 17254) ||| (2 ^ 17298) ||| (2 ^ 118098) ||| (2 ^ 218898), [2, 7]⟩,
  ⟨23908, (2 ^ 390450) ||| (2 ^ 460867), [4, 5]⟩,
  ⟨23942, (2 ^ 2704) ||| (2 ^ 17516) ||| (2 ^ 219116) ||| (2 ^ 284944), [3, 6]⟩,
  ⟨23955, (2 ^ 294105) ||| (2 ^ 400519), [6]⟩,
  ⟨23962, decodePositions 14 0x3afe0f5789e9ea9cc0730e45c92c66af8c9ae2d35c317e1a2e32e58718984584446, [0, 1, 2, 4, 5, 7, 8]⟩,
  ⟨23982, (2 ^ 17153) ||| (2 ^ 17419) ||| (2 ^ 219019) ||| (2 ^ 279233), [2, 7]⟩,
  ⟨24027, decodePositions 18 0x3844befb49b9b3773662e025dc04aa602f48b2621ebba65674ca6e6419cc802acc94d6ae7375c220b836c9, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨24034, (2 ^ 17430) ||| (2 ^ 158550) ||| (2 ^ 339990), [1, 2]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows28_checked : fifthRows28.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows28_sound : ∀ c, RowSound 5 c (savedLayer fifthRows28 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows28_checked

def fifthRows29 : List RecordedRow := [
  ⟨24048, (2 ^ 141241) ||| (2 ^ 158575) ||| (2 ^ 219055) ||| (2 ^ 282361), [3, 6]⟩,
  ⟨24053, (2 ^ 299695) ||| (2 ^ 329876) ||| (2 ^ 340015) ||| (2 ^ 390356), [4, 5]⟩,
  ⟨24203, (2 ^ 148352) ||| (2 ^ 158408) ||| (2 ^ 168512) ||| (2 ^ 390272), [4, 5]⟩,
  ⟨24216, decodePositions 16 0xde551871623e5442de86af30ae861128521c9840db481aa0e6ec11a681261024b6842ac07cea, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨24227, (2 ^ 141416) ||| (2 ^ 158408), [3]⟩,
  ⟨24231, (2 ^ 2816) ||| (2 ^ 17348), [3]⟩,
  ⟨24236, (2 ^ 77960) ||| (2 ^ 219080) ||| (2 ^ 296216) ||| (2 ^ 397016), [2, 4]⟩,
  ⟨24241, decodePositions 8 0xb75016c8e6d90ada6d2429e6804e5008a9f76f, [4, 5]⟩,
  ⟨24246, (2 ^ 299406) ||| (2 ^ 400206), [2, 4]⟩,
  ⟨24257, decodePositions 6 0x2985fd09526b07e4c3fc225f81d52, [2, 3, 4, 5]⟩,
  ⟨24261, decodePositions 8 0x74d60e99edc451b80331266024bec48e70902a, [2, 7]⟩,
  ⟨24275, decodePositions 9 0x61c07b0fad5fe52b861568846ae0e8702ceced84387, [0, 1, 3, 6, 8]⟩,
  ⟨24279, decodePositions 6 0x362eda1c474380e78ecceceb9cd83, [0, 1, 2, 4]⟩,
  ⟨24290, decodePositions 12 0xde471870cdd74dba63274c56e97dce6d9919f81a6d232d40659c8caf9, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨24306, decodePositions 8 0x9caa136dba657c4aaa974c66e249dc3b738123, [3, 6]⟩,
  ⟨24365, decodePositions 11 0x1bc766eb34dce62b9c67737e6697d4ca9899515329763dec9ce72, [0, 1, 2, 4, 6, 8, 9]⟩,
  ⟨24373, decodePositions 8 0xb9c656721acd6c597811c57e36380656c8bbca, [3, 6]⟩,
  ⟨24386, decodePositions 15 0x1d609fabf9f57dfeadef8748e49b1b49495f5d2bea197d3d2fa4d55792488242271835c9, [0, 1, 3, 6, 8, 9]⟩,
  ⟨24402, (2 ^ 247106) ||| (2 ^ 255689) ||| (2 ^ 464747) ||| (2 ^ 481315), [8, 9]⟩,
  ⟨24415, decodePositions 6 0x2e6f5dbff32fed65f5f8b91717173, [8, 9]⟩,
  ⟨24428, (2 ^ 227954) ||| (2 ^ 229074), [8, 9]⟩,
  ⟨24452, (2 ^ 60554) ||| (2 ^ 141194) ||| (2 ^ 158719) ||| (2 ^ 400639), [3, 6]⟩,
  ⟨24463, (2 ^ 17370) ||| (2 ^ 77504) ||| (2 ^ 218970), [2, 7]⟩,
  ⟨24470, (2 ^ 2609) ||| (2 ^ 17612) ||| (2 ^ 400652), [6]⟩,
  ⟨24487, (2 ^ 77409) ||| (2 ^ 399969), [0]⟩,
  ⟨24496, decodePositions 6 0x1d65b3a0ce1326c2438446a704f29, [0, 1]⟩,
  ⟨24519, (2 ^ 119214) ||| (2 ^ 338635) ||| (2 ^ 340974) ||| (2 ^ 459595), [3, 6]⟩,
  ⟨24537, decodePositions 8 0x7413ce8081cb7d393fd2fa5a5e578bc70178b6, [0, 1, 8, 9]⟩,
  ⟨24550, (2 ^ 2554) ||| (2 ^ 217446), [2, 7]⟩,
  ⟨24579, decodePositions 21 0x428f26a2e4994c928391d1893921c72430e4501c7b938f6071380defd1bdf3369246d0a4d8e11b14a3453c68508d0a011572, [0, 1, 2, 7, 8, 9]⟩,
  ⟨24586, decodePositions 9 0x7565ee9eafcb08e94fa529ec305ac5e3b81efa03dec, [0, 3, 5, 6]⟩,
  ⟨24590, (2 ^ 37114) ||| (2 ^ 39972) ||| (2 ^ 358651) ||| (2 ^ 361159), [0, 1]⟩,
  ⟨24595, (2 ^ 52943) ||| (2 ^ 55494) ||| (2 ^ 235276) ||| (2 ^ 237890), [8, 9]⟩,
  ⟨24602, (2 ^ 217530) ||| (2 ^ 272733) ||| (2 ^ 398970) ||| (2 ^ 454173), [2, 3, 4, 7]⟩,
  ⟨24618, decodePositions 8 0x2f2745db5cb623947c41b2ae33b1c638e8bbdf, [2, 7]⟩,
  ⟨24629, decodePositions 8 0xe05a77c3f64669c187d6a3a6a3af4e409904fd, [2, 4, 5, 7]⟩,
  ⟨24678, decodePositions 8 0xd7173ae2c70d9d57973af2e3234d0217d03eb4, [0, 1]⟩,
  ⟨24693, (2 ^ 46906) ||| (2 ^ 57466) ||| (2 ^ 225944) ||| (2 ^ 237812), [0, 1]⟩,
  ⟨24695, (2 ^ 63213) ||| (2 ^ 116708), [2, 7]⟩,
  ⟨24713, decodePositions 6 0x295174eccb4cadc8a02ce3f70ed0b, [2, 7]⟩,
  ⟨24780, (2 ^ 338528) ||| (2 ^ 341108), [3]⟩,
  ⟨24783, (2 ^ 116768) ||| (2 ^ 141274) ||| (2 ^ 157088) ||| (2 ^ 217568), [2, 7]⟩,
  ⟨24796, decodePositions 14 0x34709e8e11d1c19a3826f8495792baf2555e4a6bc9348cec6a3d8996b11fc910492, [2, 5]⟩,
  ⟨24801, decodePositions 9 0x616a66a3d4c1df97741ae9675ba245e590b83203e66, [0, 3, 4, 7, 8]⟩,
  ⟨24836, decodePositions 8 0x740dee8175cbc0393845f400be0757bf7af604, [0, 1, 8, 9]⟩,
  ⟨24843, decodePositions 12 0xddc836cd06d99edb2b1b44c2e82add052ba03370eaad47ad5a3591601, [2, 3, 5]⟩,
  ⟨24850, decodePositions 16 0xe04e719d860c50bdac17a7baf30e5e4a8a8ee138f665e5acbbe3965552bf3a4a8cc1ef9818e1, [3, 4, 7]⟩,
  ⟨24852, (2 ^ 116970) ||| (2 ^ 141369) ||| (2 ^ 157290) ||| (2 ^ 262329), [2, 7]⟩,
  ⟨24863, (2 ^ 2769) ||| (2 ^ 16076) ||| (2 ^ 116876) ||| (2 ^ 264849), [2, 7]⟩,
  ⟨24866, decodePositions 8 0x9c07736a2e687ecd0db741f2e83c9cbaab9484, [0, 1, 8, 9]⟩,
  ⟨24882, (2 ^ 84868) ||| (2 ^ 96510) ||| (2 ^ 470411) ||| (2 ^ 480875), [0, 1]⟩,
  ⟨24928, (2 ^ 235290) ||| (2 ^ 237878), [8, 9]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows29_checked : fifthRows29.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows29_sound : ∀ c, RowSound 5 c (savedLayer fifthRows29 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows29_checked

def fifthRows30 : List RecordedRow := [
  ⟨24932, decodePositions 6 0xbcd39702f29184521d86e138d2af, [8, 9]⟩,
  ⟨24952, (2 ^ 179996) ||| (2 ^ 278250) ||| (2 ^ 338730) ||| (2 ^ 341276), [3, 6]⟩,
  ⟨25016, decodePositions 6 0x1d088396fc2f9f85e740b9f316fbc, [8, 9]⟩,
  ⟨25021, decodePositions 6 0x1bcf6379382f4405bee8a956151f8, [8, 9]⟩,
  ⟨25024, (2 ^ 116948) ||| (2 ^ 167434) ||| (2 ^ 217748) ||| (2 ^ 389194), [2, 4]⟩,
  ⟨25040, decodePositions 11 0x1ad243553e69f17d35774aca695653f02c2f3a05bef01f9483eca, [2, 3, 4, 5, 7, 8]⟩,
  ⟨25054, decodePositions 6 0x36761280424ccd88c6081f9600a42, [2, 3, 4, 7]⟩,
  ⟨25063, decodePositions 6 0x30d4f2699e4ccc04ba78212f03f20, [0, 1]⟩,
  ⟨25072, (2 ^ 234164) ||| (2 ^ 237920), [0, 1]⟩,
  ⟨25111, decodePositions 8 0xa56574ab3d3335a660f43546763acbca316f5e, [0, 2, 4, 5, 7, 8]⟩,
  ⟨25120, (2 ^ 161387) ||| (2 ^ 443627), [3, 7]⟩,
  ⟨25131, (2 ^ 70954) ||| (2 ^ 272554) ||| (2 ^ 292714) ||| (2 ^ 453994), [2, 3, 4, 7]⟩,
  ⟨25138, decodePositions 8 0x741b6e6c99cb25b93e32f8ec5e66cb78594a88, [2, 7]⟩,
  ⟨25177, decodePositions 8 0xb05a55e442bc7756548428068289d00252003d, [3, 6]⟩,
  ⟨25182, decodePositions 10 0x1a934b4eaf690ced1eb5a2cbb44dd67bcac6d9c219503dff, [0, 1, 8, 9]⟩,
  ⟨25193, decodePositions 7 0x188148c186179302def859640953703e2e, [2, 3, 4, 8, 9]⟩,
  ⟨25197, (2 ^ 375886) ||| (2 ^ 375946) ||| (2 ^ 378392) ||| (2 ^ 380074), [0, 1, 8, 9]⟩,
  ⟨25231, decodePositions 8 0xb9d1971d56d91cda8663001859688b1dc947de, [4, 5]⟩,
  ⟨25240, (2 ^ 65240) ||| (2 ^ 266840) ||| (2 ^ 287000) ||| (2 ^ 448280), [2, 3, 4, 5]⟩,
  ⟨25272, decodePositions 16 0xb9cd16eae2c8f858f20b14e1627e2c4d25898c1c4d033ae052f80a32013ce0277e04ed209d8c, [2, 4, 5, 7]⟩,
  ⟨25283, decodePositions 8 0xb9e6b72bfad8fcd9e3a19b0c2bf9c55de8a96e, [0, 1, 8, 9]⟩,
  ⟨25287, decodePositions 8 0xb8a3370b5ade0ad9e0a1cd642b9d456978a9fe, [0, 1, 8, 9]⟩,
  ⟨25292, decodePositions 56 0xe67adc9bcafc4d5f777beee37ddbafbb6df60fbec117b56af6175e382bb69d7621eec40dd87ebb0fb6a85ad3a4da745b3a652a7c654f7ca8c29402d1b119e8cb3c4b2705ace0025c002b75f26405cb410963cb1468227bac432788182903032060440c0080190f8f31f1d83de187b108f61f1ec3c3d87077a90edea154622a8bc54810a056, [0, 1, 3, 6, 8, 9]⟩,
  ⟨25321, decodePositions 24 0xb77fd69fbac99b58bceb159362b16c55158a4b1d788355105f920b3e4161682b79055ba0aa0c1515a2a26054350a846150882a10c54208a7ef, [0, 1, 2, 3, 6, 8, 9]⟩,
  ⟨25337, decodePositions 21 0x62417c481d88fdb11716229dc3cef867e700205f516bd9ad77c9aedfb5d98fbb30d76466ec76d322e9fe6904bd1935a1cfee, [0, 1, 4, 5, 8, 9]⟩,
  ⟨25347, decodePositions 22 0x3688061d42c32137ff22f9cc5f2d6bdf4d7bd82f69fded36bda637b276f6495ec90bb7d37649aec703200033c923e3000a4480c80, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨25354, (2 ^ 305600) ||| (2 ^ 306287) ||| (2 ^ 307290) ||| (2 ^ 314996), [0, 1, 8, 9]⟩,
  ⟨25425, (2 ^ 25380) ||| (2 ^ 30476) ||| (2 ^ 468900) ||| (2 ^ 474353), [0, 1]⟩,
  ⟨25439, (2 ^ 246470) ||| (2 ^ 247008) ||| (2 ^ 428448) ||| (2 ^ 430436), [0, 1]⟩,
  ⟨25475, decodePositions 8 0xb9f7172d42d8a859d9db01f15f242a4b5d461f, [0, 1, 8, 9]⟩,
  ⟨25490, decodePositions 58 0x344db689acbf1337d732fae55ef00bddfd7b662f6cb5ec37bd86b7b0caf618dec30bd85d76d36ec405d87eb4e1367b56cebb59d6ca8c115180e5515ca8889510727abe376fc6db78db6516dbe2db5459cb8b3931671a2ce2c59c48b3851618e2c2f4519389fe713fb9bfe4b77956ec6cdd8b18f639e3c83c786400b455358a8c81518627bbc315b062ac, [0, 1, 3, 6, 8, 9]⟩,
  ⟨25495, decodePositions 12 0xda9c773d36e0cedbc06b77f92c34e56d3cada294796d17f5543e8fca3, [4, 7]⟩,
  ⟨25504, decodePositions 12 0xbaf7b73d5ae7a65bbfd961af2c34a56d1ca6fb826a6d6534e7c68ffd3, [2, 5]⟩,
  ⟨25567, decodePositions 8 0xb9efd7174ad2c459e5c79a10f1771e1e33c291, [4, 5]⟩,
  ⟨25576, (2 ^ 65286) ||| (2 ^ 118718) ||| (2 ^ 179198) ||| (2 ^ 287046), [2, 3, 4, 5]⟩,
  ⟨25622, decodePositions 8 0xbaba373af2e2715a82a1a6dc2c210576d8aabf, [3, 6]⟩,
  ⟨25627, decodePositions 12 0xb55f56a166d416d9e519555d2aa0e548b4a0a78b77f033fd9915294aa, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨25644, (2 ^ 64580) ||| (2 ^ 266180) ||| (2 ^ 286340) ||| (2 ^ 447620), [2, 3, 4, 7]⟩,
  ⟨25655, decodePositions 8 0xb8aa36eea2d7755a7d660122bdba16e9fad186, [2, 7]⟩,
  ⟨25664, decodePositions 21 0x61360c214b826aafaa35f128be00d7bf02f696decf2bd9e17b37ef66b5eca1bb8337661aeca040bb063ee0a2ae51dfca3330, [0, 1, 2, 4, 8, 9]⟩,
  ⟨25678, (2 ^ 305456) ||| (2 ^ 306714) ||| (2 ^ 306863) ||| (2 ^ 321260), [0, 1, 8, 9]⟩,
  ⟨25690, decodePositions 8 0xb9f1372e0ad908d9e5c0fe981dd4431ce06186, [0, 1, 8, 9]⟩,
  ⟨25712, decodePositions 8 0xb9adb6ec92d8a55a85a196742b8b056418aaef, [3, 6]⟩,
  ⟨25726, decodePositions 10 0x368f7dab2ab50bb6a0a6cf40caab3954fd2a51a506b9a89a, [0, 1, 2, 4, 8, 9]⟩,
  ⟨25734, decodePositions 8 0xb8bcb70bbaddd4d9e8d423dc82aa4f50f9e47b, [0, 1, 8, 9]⟩,
  ⟨25776, decodePositions 22 0x2e7a75a84eb200d630bac56958a69b14cb6286c76120d5a4167082c45057220ab141514c2a29054518a8a1150fa2a0e8540f8a808, [3, 4, 6, 8, 9]⟩,
  ⟨25796, decodePositions 21 0x6d544c28a184b5f09676129ec2435845670533e08bdbe57d7b4daf0cb5dc56bb2fb76526ec97dd92664888aa078190f010c4, [0, 1, 2, 7, 8, 9]⟩,
  ⟨25800, decodePositions 34 0x2eb6f5cea6b80bd6ebdad3845a003b4001674cecde7598feb289d64f5ac9c15936ab245d63d7ac629d8ae8b152d6281ac4f1589cab131362605c16e36dc46d8bcdb170596e0aa6c14f3c29e7053cd8a799, [0, 1, 2, 3, 4, 5, 7, 8, 9]⟩,
  ⟨25828, (2 ^ 64458) ||| (2 ^ 113498) ||| (2 ^ 173978) ||| (2 ^ 286218), [2, 3, 4, 7]⟩,
  ⟨25833, decodePositions 8 0xea3abc9e9391657225fb902b6ec6ad8e059de4, [2, 7]⟩,
  ⟨25919, decodePositions 8 0xd8059ac7cf44d0685feb8b67708b6dd8d59d60, [0, 1, 8, 9]⟩,
  ⟨25961, decodePositions 8 0xebb67d613f985a7167575966ea76dd3a7b6d9f, [0, 1, 8, 9]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows30_checked : fifthRows30.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows30_sound : ∀ c, RowSound 5 c (savedLayer fifthRows30 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows30_checked

def fifthRows31 : List RecordedRow := [
  ⟨25976, (2 ^ 144235) ||| (2 ^ 154327) ||| (2 ^ 174487) ||| (2 ^ 396247), [2, 7]⟩,
  ⟨25994, decodePositions 58 0x399ecf1615dc9bbb89276da2edb41db681b6cfb6cceed871da25bb1e5763c6ec629d898bb130762606c4beb543363256c648d8c5597bb3281565028ca015805a2f12ddde41b75f76db86db61db6c0ad8775a086a597d4a9ba953352a64a54b549e5a8b1f513e6a0abd40a4a81414ffc69ff7d3fef27fd94ef566541cadcc93dd51626e2a40c54638a8c1, [0, 1, 3, 6, 8, 9]⟩,
  ⟨25999, decodePositions 7 0x1d4c47a0e8c0c4b5b376b43ac17c080c8b, [8, 9]⟩,
  ⟨26008, decodePositions 8 0xea533d0b0695e8cf82b817d6b656d68a59c991, [8, 9]⟩,
  ⟨26054, (2 ^ 244999) ||| (2 ^ 253566) ||| (2 ^ 472253) ||| (2 ^ 483160), [8, 9]⟩,
  ⟨26059, decodePositions 14 0x39a5e731ede52f9c5cd6fcded0d7d9f00f1bff58fc3ad9375a45cb431963778f847, [0, 1, 3, 6, 8, 9]⟩,
  ⟨26094, (2 ^ 3090) ||| (2 ^ 4323) ||| (2 ^ 447843), [4, 5]⟩,
  ⟨26104, decodePositions 8 0xebb09d65079841f170399bf92ea0e5821ca103, [0, 1, 8, 9]⟩,
  ⟨26120, decodePositions 8 0xe8809cee4f9620f172919c8831c6862e98a97b, [0, 1, 8, 9]⟩,
  ⟨26142, decodePositions 12 0xe1e57c3c8b7fd4eec15dc023b76976c986c85050458657b0174800c2c, [0, 1, 2, 3, 8, 9]⟩,
  ⟨26157, decodePositions 10 0x3a987f34979f1153e099dec23bd4477a78792b0064500c26, [3, 4, 6, 8]⟩,
  ⟨26162, decodePositions 6 0x3a9bdf42237e276f7f8cf1e305a06, [2, 4, 8]⟩,
  ⟨26167, decodePositions 8 0xe88e1cef7395cc716bc7f6a4f6be9dfdf3bd7e, [0, 1, 8, 9]⟩,
  ⟨26176, decodePositions 8 0xeb9d1d635397d67174c7ef9cf8539e2433bcee, [0, 1, 8, 9]⟩,
  ⟨26178, decodePositions 55 0x1ccf63986672898e2c29b938f726d6e20ddc413b67676ceaec790d2c45a58774b0de9619bc70d51826a30454607a8c011bb722ce340cad8195702c2e0581402d280263004bde25b3bdea77904ec9b999ee31ec65b0ecb46a968212c62e52cb87e388fc6e9f8db3f1b265418adcc1588c2a0b04f750864e0f7860b412168202d0385a00, [0, 1, 3, 6, 8, 9]⟩,
  ⟨26187, (2 ^ 285138) ||| (2 ^ 325458) ||| (2 ^ 335842) ||| (2 ^ 396322), [2, 7]⟩,
  ⟨26189, (2 ^ 164178) ||| (2 ^ 264978), [9]⟩,
  ⟨26197, (2 ^ 345618) ||| (2 ^ 359211) ||| (2 ^ 480171) ||| (2 ^ 483532), [8, 9]⟩,
  ⟨26308, decodePositions 14 0x384bcefe63dfcb5bd77770a6eded9db1a1b1fc295ac4f88c5051899a6119e61964c, [0, 1, 3, 4, 8, 9]⟩,
  ⟨26313, decodePositions 8 0xe857fcd0de7c434f82a77a48ef370064300c2a, [3, 6, 8]⟩,
  ⟨26329, decodePositions 21 0x70db1e154bbbb97708eedbe6db763b6eb76dd06d8ddd93ebb22476414ec5c1d8b7bb159b62904f8809defb147f5900019640, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨26345, (2 ^ 184640) ||| (2 ^ 186296) ||| (2 ^ 193760) ||| (2 ^ 199520), [0, 1, 9]⟩,
  ⟨26376, decodePositions 8 0xb7995637b6c6e3d8b9b4438079abcee769dcc7, [2, 7]⟩,
  ⟨26383, decodePositions 6 0x27ec6cf7b463e683dfd008c680bb4, [2, 3, 4, 5]⟩,
  ⟨26392, decodePositions 8 0xd7fc9af7cf5ebdebd269cae7393ee5766caa96, [4, 5]⟩,
  ⟨26396, decodePositions 5 0x51f4a9ef98c7d3019a500bcc, [2, 3, 7]⟩,
  ⟨26406, (2 ^ 164286) ||| (2 ^ 265086), [9]⟩,
  ⟨26415, (2 ^ 3186) ||| (2 ^ 4637) ||| (2 ^ 286877) ||| (2 ^ 386226), [4, 5]⟩,
  ⟨26421, (2 ^ 23166) ||| (2 ^ 32345) ||| (2 ^ 473452) ||| (2 ^ 475865), [8, 9]⟩,
  ⟨26426, (2 ^ 244951) ||| (2 ^ 255786) ||| (2 ^ 472301) ||| (2 ^ 481012), [8, 9]⟩,
  ⟨26442, decodePositions 14 0x39a767321de5359c5d96fcf6c702d63eaeb641d68ff2d09658d7e3e05c10d680bd7, [0, 1, 3, 6, 8, 9]⟩,
  ⟨26451, (2 ^ 122372) ||| (2 ^ 123171) ||| (2 ^ 465891) ||| (2 ^ 480221), [8, 9]⟩,
  ⟨26458, decodePositions 6 0x2964ecf7cc81718a0730204e80bcc, [8, 9]⟩,
  ⟨26500, decodePositions 21 0x70c49de90bbb2376eccedc46db883b70f76e006d96dd9b3bb21676400ec5c6d8b01b14c76296de43032b603c13405f80040d, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨26505, (2 ^ 184496) ||| (2 ^ 185360) ||| (2 ^ 191996) ||| (2 ^ 200276), [0, 1, 9]⟩,
  ⟨26546, (2 ^ 396104) ||| (2 ^ 446732), [2, 7]⟩,
  ⟨26554, decodePositions 8 0xe86ebcec1795a871637ba58168642cbd7d8c77, [0, 1, 8, 9]⟩,
  ⟨26588, decodePositions 21 0x759efea5d9d195fa0fa729c3e5381c9bc3926072250e3f9fc7dbf89a1f13409ef053ddf9de3e1e40428cf81691005c100b7e, [0, 2, 3, 4, 5, 7, 8]⟩,
  ⟨26615, (2 ^ 164192) ||| (2 ^ 286625), [4, 5]⟩,
  ⟨26623, decodePositions 6 0x28d6c4f790816a0a0640176c00b90, [8, 9]⟩,
  ⟨26632, (2 ^ 434396) ||| (2 ^ 441723) ||| (2 ^ 475672) ||| (2 ^ 482043), [8, 9]⟩,
  ⟨26676, decodePositions 6 0x3890145e7681f6cc8dd942fb1d742, [2, 4, 5, 7]⟩,
  ⟨26708, (2 ^ 76722) ||| (2 ^ 145231) ||| (2 ^ 157362) ||| (2 ^ 459762), [2, 7]⟩,
  ⟨26716, (2 ^ 104900) ||| (2 ^ 165380) ||| (2 ^ 205700) ||| (2 ^ 387140), [2, 3, 4, 7]⟩,
  ⟨26721, decodePositions 8 0xe91d3cf3679d9371bbc1a6522db2855d10a5fc, [2, 7]⟩,
  ⟨26743, (2 ^ 4136) ||| (2 ^ 11937) ||| (2 ^ 72417) ||| (2 ^ 455457), [2, 7]⟩,
  ⟨26744, (2 ^ 24176) ||| (2 ^ 24492) ||| (2 ^ 434080) ||| (2 ^ 441568), [8, 9]⟩,
  ⟨26758, decodePositions 8 0xdaad93f3b27dd8285b0297e452fb8a55714aaa, [8, 9]⟩,
  ⟨26765, decodePositions 12 0xbb04364cf6c99cd92dd812f2e518db981b72a36e53ac8f8ccd118f5f9, [4, 7]⟩,
  ⟨26766, (2 ^ 3967) ||| (2 ^ 12148) ||| (2 ^ 165247) ||| (2 ^ 455668), [2, 7]⟩,
  ⟨26773, decodePositions 12 0xec30bd65c7a582f1cf9e26434ea867e61af7435afe6b548d65d59d861, [2, 5]⟩,
  ⟨26781, (2 ^ 145147) ||| (2 ^ 157467) ||| (2 ^ 165307) ||| (2 ^ 459867), [2, 7]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows31_checked : fifthRows31.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows31_sound : ∀ c, RowSound 5 c (savedLayer fifthRows31 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows31_checked


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
