module

public import Rubik.OddHTMRoutedPhaseTraceFour
public import Rubik.OddHTMRoutedPhaseSparse

/-! Check a batch of saved corner rows at radius 5. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def fifthRows32 : List RecordedRow := [
  ⟨26788, decodePositions 8 0xd2653a4c6747f4e8e493d5b87a5b4f4179e81f, [0, 1, 8, 9]⟩,
  ⟨26793, (2 ^ 226075) ||| (2 ^ 226213) ||| (2 ^ 373361) ||| (2 ^ 380909), [8, 9]⟩,
  ⟨26827, (2 ^ 64507) ||| (2 ^ 145147) ||| (2 ^ 150411) ||| (2 ^ 392331), [3, 6]⟩,
  ⟨26866, (2 ^ 124951) ||| (2 ^ 132530) ||| (2 ^ 470349) ||| (2 ^ 475250), [0, 1]⟩,
  ⟨26875, (2 ^ 184735) ||| (2 ^ 188211) ||| (2 ^ 428817) ||| (2 ^ 430131), [0, 1]⟩,
  ⟨26900, decodePositions 6 0x38271d2c639f87ec8efd33d1a377f, [2, 7]⟩,
  ⟨26902, (2 ^ 64639) ||| (2 ^ 210616) ||| (2 ^ 286399) ||| (2 ^ 392056), [3, 6]⟩,
  ⟨26933, decodePositions 8 0xd25d7a47b347a6e8f08974d72e5b2585dcaf4b, [0, 1, 8, 9]⟩,
  ⟨26988, decodePositions 14 0x36203ec405d8801b0ff7134354b23a964552c86a58f45ee4647c89d6191bd213a86, [4, 7]⟩,
  ⟨26999, decodePositions 9 0x76186e8b81cb41b8e7c45ede785b8f05707e5105f24, [0, 2, 3, 5, 8]⟩,
  ⟨27004, (2 ^ 62774) ||| (2 ^ 104778) ||| (2 ^ 165258) ||| (2 ^ 284534), [2, 3, 4, 7]⟩,
  ⟨27009, decodePositions 8 0xe8d27cafa3937e71c366f9a0deba1bafe371ca, [2, 7]⟩,
  ⟨27024, decodePositions 10 0x3a9a4f451ce5a5bc71527ddd4fb78431127c9b407dd00f78, [0, 2, 4, 5, 7]⟩,
  ⟨27044, (2 ^ 104766), [4]⟩,
  ⟨27074, decodePositions 8 0xb5a6363eb6c744d8e7a16c442b63c56b88ac4b, [3, 6]⟩,
  ⟨27083, (2 ^ 346961) ||| (2 ^ 347034) ||| (2 ^ 347174) ||| (2 ^ 347539), [1, 8, 9]⟩,
  ⟨27087, decodePositions 18 0x36af366220cb0e79103f21e8e4291c84b19067f20ace4029c7fd18ba1316ebc5fe6648b4a1b6808b3010da, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨27090, decodePositions 6 0x39b7772d0da1f633f03d6a672caf7, [0, 1, 4]⟩,
  ⟨27127, (2 ^ 205880) ||| (2 ^ 455758), [2, 7]⟩,
  ⟨27137, decodePositions 8 0xd2581a499b478868ddb6f720de96db97ab727e, [0, 1, 8, 9]⟩,
  ⟨27164, (2 ^ 64446) ||| (2 ^ 145086) ||| (2 ^ 150461) ||| (2 ^ 392381), [3, 6]⟩,
  ⟨27172, decodePositions 21 0x6ff17dfe1dbda9f70c7edf16dbe0fb375b66d7ecda1d98cfb2d3b6594ec9f5d9371b15bf62b33244450d888e011184f8f59f, [0, 1, 2, 7, 8, 9]⟩,
  ⟨27177, decodePositions 9 0x761dfe6f8f3f30a7e5f14c8429778528300861010be, [3, 4, 6, 8]⟩,
  ⟨27180, (2 ^ 124868) ||| (2 ^ 125163) ||| (2 ^ 429837) ||| (2 ^ 430125), [0, 1]⟩,
  ⟨27191, (2 ^ 306498) ||| (2 ^ 307079) ||| (2 ^ 372005) ||| (2 ^ 372545), [8, 9]⟩,
  ⟨27206, decodePositions 6 0x36b54cfe299f86466fa4091481032, [8, 9]⟩,
  ⟨27211, (2 ^ 185586) ||| (2 ^ 197832) ||| (2 ^ 431884) ||| (2 ^ 439752), [8, 9]⟩,
  ⟨27252, (2 ^ 205640) ||| (2 ^ 266120) ||| (2 ^ 403124) ||| (2 ^ 463604), [2, 4]⟩,
  ⟨27257, (2 ^ 429840) ||| (2 ^ 442760) ||| (2 ^ 470160) ||| (2 ^ 482843), [0, 1]⟩,
  ⟨27261, (2 ^ 428412) ||| (2 ^ 430100) ||| (2 ^ 467896) ||| (2 ^ 468732), [0, 1]⟩,
  ⟨27295, decodePositions 6 0x27ee7cfbd481f28a175008e780fd4, [8, 9]⟩,
  ⟨27304, (2 ^ 424323) ||| (2 ^ 435464) ||| (2 ^ 464643) ||| (2 ^ 468239), [8, 9]⟩,
  ⟨27319, decodePositions 6 0x207be2568846df8665f017a400fbc, [2, 3, 4, 7]⟩,
  ⟨27328, decodePositions 12 0xe8ae9d0a2396ca71cacd4fe9a1e3f431c67f2c9f76d3ee011b7b236c0, [0, 2, 4, 5, 7, 8]⟩,
  ⟨27360, decodePositions 16 0xc8c618f71f1ee063dbec4e8f89d01dd703bad83c53476218a270144d80b1b413b1804ed00042, [0, 3, 8]⟩,
  ⟨27371, decodePositions 8 0x63c0c95c5918e311c1612fcc1fb482ceb04f6e, [0, 1]⟩,
  ⟨27375, decodePositions 7 0x18859a2ccb23256130441fa582ca304ffe, [0, 1]⟩,
  ⟨27380, (2 ^ 32196) ||| (2 ^ 36612) ||| (2 ^ 435396) ||| (2 ^ 439812), [2, 4, 5, 7]⟩,
  ⟨27388, decodePositions 10 0x35a9deafeed5f95abddd1896227522f4f65d2dc04f600012, [2, 4, 5, 7, 8]⟩,
  ⟨27393, decodePositions 6 0x3774a2a0144a2a88c4a8150a009ea, [2, 3, 4, 7]⟩,
  ⟨27430, (2 ^ 2551) ||| (2 ^ 8646) ||| (2 ^ 264631) ||| (2 ^ 284791), [4, 5]⟩,
  ⟨27466, (2 ^ 2576) ||| (2 ^ 10806) ||| (2 ^ 71286), [4, 5]⟩,
  ⟨27479, (2 ^ 2574) ||| (2 ^ 13916) ||| (2 ^ 63054) ||| (2 ^ 396956), [3, 6]⟩,
  ⟨27510, decodePositions 6 0x378c3205c240b0e78c78eca39945f, [0, 1, 2, 4]⟩,
  ⟨27525, decodePositions 8 0xd2c05a57534ab96954b8b23c3b41c3de304f86, [0, 1, 3, 6, 8]⟩,
  ⟨27542, decodePositions 6 0x311262714c463a64d930250600a93, [0, 1]⟩,
  ⟨27547, (2 ^ 303907) ||| (2 ^ 305107), [0, 1]⟩,
  ⟨27555, (2 ^ 47120) ||| (2 ^ 52796), [0, 1]⟩,
  ⟨27562, decodePositions 6 0x22c9631e2c4aff88c7b0185e00aac, [0, 1]⟩,
  ⟨27575, (2 ^ 264810) ||| (2 ^ 391748), [4, 5]⟩,
  ⟨27577, decodePositions 7 0x19cb3b2b0463ec6c7d018f9bf1427e2800, [0, 4, 8]⟩,
  ⟨27584, (2 ^ 2659) ||| (2 ^ 10676) ||| (2 ^ 103459) ||| (2 ^ 272756), [2, 7]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows32_checked : fifthRows32.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows32_sound : ∀ c, RowSound 5 c (savedLayer fifthRows32 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows32_checked

def fifthRows33 : List RecordedRow := [
  ⟨27593, decodePositions 9 0x6c190d6c1e8c98914160998c1329c140280591000ec, [0, 2, 3, 6]⟩,
  ⟨27598, (2 ^ 2539) ||| (2 ^ 6356) ||| (2 ^ 167636) ||| (2 ^ 446059), [2, 7]⟩,
  ⟨27608, (2 ^ 2707) ||| (2 ^ 10446) ||| (2 ^ 103507) ||| (2 ^ 204307), [2, 7]⟩,
  ⟨27627, (2 ^ 224311) ||| (2 ^ 234427), [0, 1]⟩,
  ⟨27634, decodePositions 6 0x304ae2585c4626e47570188e009f7, [0, 1]⟩,
  ⟨27648, decodePositions 6 0x346a5e8d1b775be7c02cf7ed944df, [0, 2, 4]⟩,
  ⟨27659, decodePositions 9 0x6c56bd6b53ac2d75858eb0ad815c6eef0d09179d9cb, [0, 2, 3, 5, 8]⟩,
  ⟨27663, decodePositions 8 0xd826bb04c76096ea5294ee9688c3cecb599483, [0, 4, 7, 8]⟩,
  ⟨27668, decodePositions 20 0xd2973a52d74a58e4635c8c63918b72246e3dc5c7b838f6f71436da875ab373566d6acd8bbb1b479368d0aca28d8bc75, [0, 1, 2, 3, 4, 6, 8]⟩,
  ⟨27681, (2 ^ 204475) ||| (2 ^ 454388), [4, 5]⟩,
  ⟨27703, (2 ^ 2635) ||| (2 ^ 11756) ||| (2 ^ 204235) ||| (2 ^ 293996), [3, 6]⟩,
  ⟨27732, decodePositions 10 0x360af6c0c3d8125a955dfe01be0974633089ef8052c0007e, [2, 4, 5, 7, 8]⟩,
  ⟨27743, decodePositions 6 0x37396298ac493d88c658115600a56, [2, 3, 4, 5]⟩,
  ⟨27774, decodePositions 6 0x20517aab7641c64837dcf1771d917, [0, 1, 2, 4]⟩,
  ⟨27789, decodePositions 9 0x69604d2ba5a55ef4aa15d8d763bdc515bc421b04f56, [0, 1, 2, 3, 6, 8]⟩,
  ⟨27799, decodePositions 6 0x205122407446348650900c9a00a64, [2, 3, 4, 7]⟩,
  ⟨27808, decodePositions 12 0xd6cd1ac16357fbeaf749ecc53b2317fac2ff185fce8b77d118d1227cc, [0, 2, 4, 5, 7, 8]⟩,
  ⟨27827, decodePositions 9 0x68d21d19d28c71d13f8221e4410ae764bc0543800b0, [0, 3, 6]⟩,
  ⟨27831, decodePositions 17 0x67161ce2bb9afe7300ce577dc9d2b8faf71f44e3e31c7c5b8bfb71634e21a48b211029215fb200a88, [0, 1, 2, 4, 8, 9]⟩,
  ⟨27849, (2 ^ 2826) ||| (2 ^ 11852) ||| (2 ^ 72332) ||| (2 ^ 385866), [3, 6]⟩,
  ⟨27854, (2 ^ 2828) ||| (2 ^ 389166), [2, 7]⟩,
  ⟨27875, decodePositions 17 0x6f494ce2bb9afe7345ce5781caefb93a571f60e3ebdc7cb38f8b717f6e2c6963d30653608e2a00b18, [0, 1, 2, 4, 8, 9]⟩,
  ⟨27879, decodePositions 9 0x68d79d1aa28c95d1440221a741128766fc058b80140, [0, 3, 6]⟩,
  ⟨27895, (2 ^ 2875) ||| (2 ^ 14012) ||| (2 ^ 215612) ||| (2 ^ 285115), [3, 6]⟩,
  ⟨27913, decodePositions 7 0x199d2330c763ecfc7ccd8f88313f7e27a0, [0, 2, 8]⟩,
  ⟨27920, (2 ^ 2647) ||| (2 ^ 11132) ||| (2 ^ 163927) ||| (2 ^ 454652), [4, 5]⟩,
  ⟨27929, decodePositions 9 0x6b050d499eef09119012288c110dc13ea805610014c, [3, 4, 6]⟩,
  ⟨27934, (2 ^ 2599) ||| (2 ^ 8972) ||| (2 ^ 109772) ||| (2 ^ 264679), [4, 5]⟩,
  ⟨27939, (2 ^ 44597) ||| (2 ^ 44813), [8, 9]⟩,
  ⟨27955, (2 ^ 377093) ||| (2 ^ 380117), [8, 9]⟩,
  ⟨27991, decodePositions 5 0x409e8462d064fa0158e00a28, [2, 3, 4, 5]⟩,
  ⟨28000, decodePositions 12 0xebe11d7903aef673e5cd8181b026f60366a4989ec4d3b14118b322790, [0, 2, 4, 5, 7, 8]⟩,
  ⟨28031, (2 ^ 167468) ||| (2 ^ 284875), [2, 7]⟩,
  ⟨28043, (2 ^ 2672) ||| (2 ^ 11588), [3]⟩,
  ⟨28047, (2 ^ 2720) ||| (2 ^ 13748), [3]⟩,
  ⟨28052, decodePositions 20 0xd8041ad83353206a4ccd1b19a3543469668d20d12e7a25c33c49e7890ceb879d7011890227843b11013b2004f000044, [0, 1, 2, 3, 4, 5, 7, 8]⟩,
  ⟨28065, (2 ^ 70988) ||| (2 ^ 103410), [2, 7]⟩,
  ⟨28070, decodePositions 5 0x458b463b688c5d0253600a34, [0, 1]⟩,
  ⟨28075, (2 ^ 376376) ||| (2 ^ 381932), [0, 1]⟩,
  ⟨28089, (2 ^ 3234) ||| (2 ^ 3600) ||| (2 ^ 104400), [2, 7]⟩,
  ⟨28099, (2 ^ 3606) ||| (2 ^ 8937) ||| (2 ^ 64086) ||| (2 ^ 391977), [3, 6]⟩,
  ⟨28107, (2 ^ 23796) ||| (2 ^ 24872) ||| (2 ^ 436672) ||| (2 ^ 438976), [8, 9]⟩,
  ⟨28114, decodePositions 7 0x13f9a20914197f429acc53588a49d14936, [8, 9]⟩,
  ⟨28117, (2 ^ 3931) ||| (2 ^ 18765) ||| (2 ^ 119565) ||| (2 ^ 401805), [4, 5]⟩,
  ⟨28133, decodePositions 8 0xb43bf64caac92158e27187142bf70561f0abc0, [0, 1, 8, 9]⟩,
  ⟨28141, (2 ^ 84558) ||| (2 ^ 99018) ||| (2 ^ 470111) ||| (2 ^ 483794), [0, 1]⟩,
  ⟨28178, decodePositions 8 0xb7e4b637c6c5c958b77108ca173a42e7105331, [2, 7]⟩,
  ⟨28187, decodePositions 5 0x5e7729f6653e37a2ed900cde, [2, 3, 4, 5]⟩,
  ⟨28191, decodePositions 8 0xd8499b07535f99ebc571d4183a650574a8aa5e, [4, 5]⟩,
  ⟨28194, (2 ^ 64098) ||| (2 ^ 205218), [2, 4]⟩,
  ⟨28204, decodePositions 8 0xb445764b4ac960d8dc72a75652864a49793f47, [0, 1, 8, 9]⟩,
  ⟨28224, (2 ^ 205207) ||| (2 ^ 285847), [1]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows33_checked : fifthRows33.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows33_sound : ∀ c, RowSound 5 c (savedLayer fifthRows33 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows33_checked

def fifthRows34 : List RecordedRow := [
  ⟨28232, (2 ^ 3066) ||| (2 ^ 3817) ||| (2 ^ 285306) ||| (2 ^ 386857), [2, 7]⟩,
  ⟨28244, decodePositions 6 0x2e5625a2441200819e102e6b84f4b, [0, 1]⟩,
  ⟨28274, decodePositions 8 0xb582363ecac7d4d8e8d16e9c2b5dc562b8ac45, [3, 6]⟩,
  ⟨28283, decodePositions 18 0x33605e4e88c881f90f472148e4258c833f905672014e3fe8c605f8b0b2f3b3412da331cc3fd68098d00f26, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨28287, (2 ^ 346598) ||| (2 ^ 346675) ||| (2 ^ 347249) ||| (2 ^ 347610), [1, 8, 9]⟩,
  ⟨28290, decodePositions 8 0xe6b9dcaf863888b22575a72cb26fc114880ed7, [0, 1, 2, 3, 6]⟩,
  ⟨28306, (2 ^ 3830) ||| (2 ^ 104630), [3, 6]⟩,
  ⟨28308, (2 ^ 265916) ||| (2 ^ 402046), [4, 5]⟩,
  ⟨28331, decodePositions 6 0x369bacff7a9f5ea662d409bd00ef5, [8, 9]⟩,
  ⟨28332, (2 ^ 3726) ||| (2 ^ 18910) ||| (2 ^ 285966) ||| (2 ^ 401950), [4, 5]⟩,
  ⟨28335, (2 ^ 246906) ||| (2 ^ 254136) ||| (2 ^ 431764) ||| (2 ^ 435576), [8, 9]⟩,
  ⟨28350, (2 ^ 3330) ||| (2 ^ 3601) ||| (2 ^ 63810) ||| (2 ^ 265410), [4, 5]⟩,
  ⟨28362, (2 ^ 64231) ||| (2 ^ 210268) ||| (2 ^ 285991) ||| (2 ^ 391708), [3, 6]⟩,
  ⟨28399, (2 ^ 3925) ||| (2 ^ 4172) ||| (2 ^ 165205) ||| (2 ^ 266252), [3, 6]⟩,
  ⟨28405, (2 ^ 14032) ||| (2 ^ 285980) ||| (2 ^ 397072), [2, 7]⟩,
  ⟨28417, decodePositions 8 0xd1c3ba3856a4bfd497d64480412780c2f00ec0, [0, 1]⟩,
  ⟨28425, (2 ^ 265016) ||| (2 ^ 386701), [2, 7]⟩,
  ⟨28433, (2 ^ 306176) ||| (2 ^ 320900) ||| (2 ^ 369118) ||| (2 ^ 382858), [0, 1]⟩,
  ⟨28517, decodePositions 8 0xb43f564c0ec905d8e415d746b60ed6721acd4b, [0, 1, 8, 9]⟩,
  ⟨28542, decodePositions 8 0xd2303a45e747fce8e513d5ce7a5ecf3641e6b5, [0, 1, 8, 9]⟩,
  ⟨28557, (2 ^ 225637) ||| (2 ^ 226651) ||| (2 ^ 375893) ||| (2 ^ 378377), [8, 9]⟩,
  ⟨28565, (2 ^ 225680) ||| (2 ^ 225709) ||| (2 ^ 226579) ||| (2 ^ 231620), [0, 1, 8, 9]⟩,
  ⟨28568, decodePositions 7 0x179d027d803c402784bcf0699e0010fcec, [2, 3, 4, 8, 9]⟩,
  ⟨28573, decodePositions 11 0x180146fa86df4ddbe75b7c5a6f0b0de131bbb523ee400c8e80f50, [0, 1, 3, 8, 9]⟩,
  ⟨28582, decodePositions 8 0xd394fa6e8b4d7be98420c1aa17db02ee005d8b, [3, 6]⟩,
  ⟨28591, (2 ^ 3938) ||| (2 ^ 64076) ||| (2 ^ 205538), [4, 5]⟩,
  ⟨28603, (2 ^ 3667) ||| (2 ^ 8984) ||| (2 ^ 64147) ||| (2 ^ 392024), [3, 6]⟩,
  ⟨28622, decodePositions 8 0xd21d1a42d747c468e8316e902d90c565f0ac0f, [0, 1, 8, 9]⟩,
  ⟨28635, (2 ^ 81483) ||| (2 ^ 84566) ||| (2 ^ 424203) ||| (2 ^ 439880), [8, 9]⟩,
  ⟨28642, (2 ^ 3926) ||| (2 ^ 166076) ||| (2 ^ 266876) ||| (2 ^ 327356), [8, 9]⟩,
  ⟨28644, (2 ^ 3932) ||| (2 ^ 13924) ||| (2 ^ 175204), [7]⟩,
  ⟨28703, decodePositions 8 0xd234fa41e347ad68eb8b4acf690e2ce2359b11, [0, 1, 8, 9]⟩,
  ⟨28705, (2 ^ 3835) ||| (2 ^ 13781) ||| (2 ^ 396821) ||| (2 ^ 447355), [2, 7]⟩,
  ⟨28715, (2 ^ 3698) ||| (2 ^ 4074), [3]⟩,
  ⟨28761, (2 ^ 63908) ||| (2 ^ 104462), [4, 5]⟩,
  ⟨28766, (2 ^ 369272) ||| (2 ^ 377444), [0, 1]⟩,
  ⟨28771, decodePositions 6 0x22e6a321d4480708d6500c7c00e54, [0, 1]⟩,
  ⟨28781, decodePositions 8 0xd54f1a0c5b3c91e790bba5fb63846c671d8ccb, [4, 5]⟩,
  ⟨28784, decodePositions 5 0x4fb199ef38c7c707bee00f19, [2, 3, 4, 7]⟩,
  ⟨28789, decodePositions 5 0x5357d9f4c0c87807d5000e60, [2, 3, 4, 5]⟩,
  ⟨28798, decodePositions 8 0xd5d49ab98b559fea9cbb7dff6f62ecc4cd97af, [2, 7]⟩,
  ⟨28807, (2 ^ 105486) ||| (2 ^ 266766), [2, 4]⟩,
  ⟨28816, decodePositions 10 0x3ac9674301e60cbc67927f454fe480fd021af94094501248, [0, 2, 4, 5, 7]⟩,
  ⟨28863, (2 ^ 4655) ||| (2 ^ 4734) ||| (2 ^ 105534) ||| (2 ^ 448175), [3, 6]⟩,
  ⟨28884, decodePositions 6 0x37e276100e90c9cc976956e70fe9a, [2, 4, 5, 7]⟩,
  ⟨28899, decodePositions 8 0xb4be7648eec73158e2e17eec2c41857ea0abc8, [0, 1, 8, 9]⟩,
  ⟨28906, (2 ^ 85494) ||| (2 ^ 91494) ||| (2 ^ 471011) ||| (2 ^ 475010), [0, 1]⟩,
  ⟨28922, decodePositions 8 0xb4ceb64d46c74a58e6f7a634efe3ddb0a3b5ef, [0, 1, 8, 9]⟩,
  ⟨28949, decodePositions 6 0x230863260c488848e7300e810128c, [0, 1]⟩,
  ⟨28957, (2 ^ 370306) ||| (2 ^ 379774), [0, 1]⟩,
  ⟨28969, decodePositions 21 0x71057e209dc2adf70c36e15fdbe3fb369b66ceecc61d9851b2d9b65abecb2fd93f3b173f62e35eb748aadea24d0099a006ef, [0, 1, 4, 5, 8, 9]⟩,
  ⟨28974, (2 ^ 125463) ||| (2 ^ 125768) ||| (2 ^ 430413) ||| (2 ^ 430701), [0, 1]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows34_checked : fifthRows34.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows34_sound : ∀ c, RowSound 5 c (savedLayer fifthRows34 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows34_checked

def fifthRows35 : List RecordedRow := [
  ⟨28985, decodePositions 9 0x74affe740f3fcca7f9714e2c298f85285009990132e, [2, 3, 6, 8]⟩,
  ⟨28989, (2 ^ 306210) ||| (2 ^ 307367) ||| (2 ^ 371705) ||| (2 ^ 372845), [8, 9]⟩,
  ⟨28998, (2 ^ 4879) ||| (2 ^ 12064) ||| (2 ^ 294304) ||| (2 ^ 455584), [4, 5]⟩,
  ⟨29030, (2 ^ 4553) ||| (2 ^ 5036) ||| (2 ^ 166316) ||| (2 ^ 266633), [3, 6]⟩,
  ⟨29065, decodePositions 15 0x1ab79f56f2eade0d5bbb8419aa729d4e52a9ca35393a310a3271433aa8491981c1301394, [2, 5]⟩,
  ⟨29081, decodePositions 8 0xeb221d2d9b97df719c8bd79cf1231dfd632712, [0, 4, 7, 8]⟩,
  ⟨29114, (2 ^ 298687) ||| (2 ^ 327560) ||| (2 ^ 339007) ||| (2 ^ 459967), [4, 5]⟩,
  ⟨29116, decodePositions 7 0x1a48c74914d4e47a9c8ac9c2121d923ac8, [0, 1]⟩,
  ⟨29121, (2 ^ 307400) ||| (2 ^ 313556) ||| (2 ^ 370162) ||| (2 ^ 374362), [0, 1]⟩,
  ⟨29152, (2 ^ 305714) ||| (2 ^ 305754), [8, 9]⟩,
  ⟨29156, decodePositions 6 0x2e700dbfd97eb02f9d65e2533bf9a, [8, 9]⟩,
  ⟨29163, (2 ^ 225715) ||| (2 ^ 226573) ||| (2 ^ 226616), [1, 8, 9]⟩,
  ⟨29170, decodePositions 13 0x61e69bea237ca06f8b2df159bc25b776e6eed6d08a19fdf090f851d1c0ff38, [0, 1, 2, 3, 8, 9]⟩,
  ⟨29174, decodePositions 8 0x9fe093f5622fec3c3fe784b4f06a9e00332684, [2, 3, 4, 8, 9]⟩,
  ⟨29179, decodePositions 8 0xd39b5a68df4cbd698870c40218710300c05eb7, [3, 6]⟩,
  ⟨29191, decodePositions 5 0x267ca473986713020450128c, [2, 3, 5]⟩,
  ⟨29200, decodePositions 12 0xeb189d4f2b98037197cb0089536a2a50fd40fc9fd0d3f9411ce323990, [0, 2, 4, 5, 7, 8]⟩,
  ⟨29232, (2 ^ 105560) ||| (2 ^ 166040) ||| (2 ^ 206360) ||| (2 ^ 387800), [2, 3, 4, 5]⟩,
  ⟨29252, decodePositions 8 0xeb711cd90f9889719589cb11320de55334a358, [4, 5]⟩,
  ⟨29335, decodePositions 6 0x2e18dda6b3424367d6ccf5679d9e3, [0, 1]⟩,
  ⟨29344, (2 ^ 206287) ||| (2 ^ 286927), [1]⟩,
  ⟨29378, decodePositions 11 0x17af4ee0a0d906db201b640262a84c0649750e6dd74dbae6b7573, [2, 5]⟩,
  ⟨29383, (2 ^ 4747) ||| (2 ^ 12176) ||| (2 ^ 166027) ||| (2 ^ 455696), [4, 5]⟩,
  ⟨29392, (2 ^ 145807) ||| (2 ^ 157490) ||| (2 ^ 165967) ||| (2 ^ 459890), [4, 5]⟩,
  ⟨29394, decodePositions 12 0xec3cbd2d97a2b0f19c9825e6c2a4d6c29ad58359c36a24cc1be081333, [4, 7]⟩,
  ⟨29404, (2 ^ 61994) ||| (2 ^ 105606) ||| (2 ^ 166086) ||| (2 ^ 283754), [2, 3, 4, 5]⟩,
  ⟨29409, decodePositions 8 0xeb973cfa979d8c7192ab74196d396d8ac59c46, [4, 5]⟩,
  ⟨29424, (2 ^ 276224) ||| (2 ^ 448340), [7]⟩,
  ⟨29432, (2 ^ 375221) ||| (2 ^ 381689), [8, 9]⟩,
  ⟨29437, (2 ^ 366751) ||| (2 ^ 367783), [8, 9]⟩,
  ⟨29451, decodePositions 8 0xe5f07c999f9321f1be3b4b876488ec76458e11, [0, 1, 8, 9]⟩,
  ⟨29466, (2 ^ 387896) ||| (2 ^ 459824), [4, 5]⟩,
  ⟨29502, (2 ^ 4831) ||| (2 ^ 11969) ||| (2 ^ 387871) ||| (2 ^ 455489), [4, 5]⟩,
  ⟨29511, (2 ^ 4394) ||| (2 ^ 4770), [3]⟩,
  ⟨29543, (2 ^ 3354) ||| (2 ^ 4329) ||| (2 ^ 164634) ||| (2 ^ 204954), [2, 7]⟩,
  ⟨29558, (2 ^ 119202) ||| (2 ^ 326036) ||| (2 ^ 340962) ||| (2 ^ 401442), [4, 5]⟩,
  ⟨29570, decodePositions 56 0xdc76fb8ebb7127ed9dfdb3adb668f6316ec62bd8c53b18a363136c625d8be7b17ab6263ec4beceedd9dd9ecf6fd8b2eb164f62bcea3b8547689653f27bba4f73c9eb36ff9cdbca9b77836ee83b45c7689cd3c51a74e34e9868208d04019ede32d5465aa0cb389966f32cda659b0cb35196693273c64e705d870aa6a154602a8a02db805b68, [0, 1, 3, 6, 8, 9]⟩,
  ⟨29586, (2 ^ 94011) ||| (2 ^ 99027) ||| (2 ^ 477051) ||| (2 ^ 482067), [2, 4, 5, 7]⟩,
  ⟨29622, (2 ^ 11914) ||| (2 ^ 104058) ||| (2 ^ 455434), [3, 6]⟩,
  ⟨29643, decodePositions 12 0xbcaff67d8ec611d8bcab1763007cdc02fb6ff16df2edbdf9419f8ee73, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨29650, decodePositions 8 0xe813bcecef9aeaf15732e11c59538a4eb9483f, [3, 6]⟩,
  ⟨29665, decodePositions 14 0x36d3d68c2cd17d3a2ec745d1d48a7a911552056a3ff40d18517f465c600afd00d58, [0, 1, 3, 6, 8, 9]⟩,
  ⟨29681, (2 ^ 225176) ||| (2 ^ 240836) ||| (2 ^ 368506) ||| (2 ^ 379534), [0, 1]⟩,
  ⟨29701, (2 ^ 104166) ||| (2 ^ 325926) ||| (2 ^ 338986) ||| (2 ^ 459946), [3, 6]⟩,
  ⟨29719, (2 ^ 3380) ||| (2 ^ 12093) ||| (2 ^ 104180) ||| (2 ^ 455613), [3, 6]⟩,
  ⟨29734, (2 ^ 4523) ||| (2 ^ 65003) ||| (2 ^ 205052), [2, 7]⟩,
  ⟨29749, (2 ^ 346147) ||| (2 ^ 361272) ||| (2 ^ 469269) ||| (2 ^ 482232), [0, 1]⟩,
  ⟨29758, (2 ^ 83899) ||| (2 ^ 87675) ||| (2 ^ 428781) ||| (2 ^ 430395), [0, 1]⟩,
  ⟨29852, decodePositions 17 0x730d2c8927912331e2fe3c5dc78b18f1571439e286cb3dbd3e3ae7c74bbde45c4a4b18c8a3f20b2de, [0, 3, 6, 8, 9]⟩,
  ⟨29870, (2 ^ 104120) ||| (2 ^ 325880) ||| (2 ^ 339035) ||| (2 ^ 459995), [3, 6]⟩,
  ⟨29872, (2 ^ 285560) ||| (2 ^ 325880) ||| (2 ^ 341113) ||| (2 ^ 401593), [4, 5]⟩,
  ⟨29916, decodePositions 7 0x1ad5535249d48b2a909cad669336d234d4, [2, 6, 8, 9]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows35_checked : fifthRows35.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows35_sound : ∀ c, RowSound 5 c (savedLayer fifthRows35 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows35_checked

def fifthRows36 : List RecordedRow := [
  ⟨29927, decodePositions 7 0x1d4b6b98b7f28feda41d036c8a47614844, [0, 3, 6, 8, 9]⟩,
  ⟨29933, decodePositions 8 0xba39763856c705d8ce0b061752052a3f353e20, [4, 5]⟩,
  ⟨29936, decodePositions 8 0xd5859aaae35477ea8a773158e5ce1b7fa36f06, [2, 7]⟩,
  ⟨29941, (2 ^ 63846) ||| (2 ^ 204966), [2, 4]⟩,
  ⟨29950, decodePositions 6 0x2f4ddcfd7b9f18d17fec08bd80cc6, [2, 3, 4, 7]⟩,
  ⟨29978, decodePositions 10 0x2cf99d8bfab172762e062841b808f6e04edbf05b7d7320ef, [0, 1, 2, 4, 8, 9]⟩,
  ⟨29994, decodePositions 8 0xe9203d150f9b7af15432de345a048a5879486f, [3, 6]⟩,
  ⟨30031, decodePositions 6 0x2e8e6db5053069a59a14a48314832, [8, 9]⟩,
  ⟨30044, (2 ^ 225090) ||| (2 ^ 225098), [8, 9]⟩,
  ⟨30071, (2 ^ 205148) ||| (2 ^ 447911), [2, 7]⟩,
  ⟨30078, decodePositions 7 0x1ad56f5246548aea90a5036d0176900df4, [3, 4, 8, 9]⟩,
  ⟨30093, decodePositions 8 0xe8425cc73f94af283923cce865eb8a4521488c, [0, 2, 3, 6, 8, 9]⟩,
  ⟨30108, decodePositions 16 0xdb555a2ff345f0e8bb9d16e7522eaa452d482ea902f171a206d428c2a47ad48d4a0cbd41026a, [0, 1, 3, 6, 8, 9]⟩,
  ⟨30119, (2 ^ 225320) ||| (2 ^ 234140) ||| (2 ^ 368554) ||| (2 ^ 377386), [0, 1]⟩,
  ⟨30127, (2 ^ 104275) ||| (2 ^ 164755) ||| (2 ^ 274209) ||| (2 ^ 455649), [3, 6]⟩,
  ⟨30136, (2 ^ 104371) ||| (2 ^ 164851) ||| (2 ^ 278409) ||| (2 ^ 459849), [3, 6]⟩,
  ⟨30138, decodePositions 52 0xe67bbca277937cf14b1da25fa2b8b4570e8addd15b17d836f6ceded99bdabb7b566ecd8dd9ada8ee151dbea3b5d4769818def4675e32ebc4b9764e2cc43d9884b206b640cac80b59014b152b5c49eb46ad6821ac79751642a0abcf2981e52f3ca56794a4cf709966f2b11e51faca34193dd70c7c418f8431ee863d8, [0, 1, 3, 6, 8, 9]⟩,
  ⟨30180, decodePositions 6 0x31089d34d39f3e7036cd3809a3533, [4, 5]⟩,
  ⟨30253, (2 ^ 5388) ||| (2 ^ 10089) ||| (2 ^ 110889) ||| (2 ^ 287628), [2, 7]⟩,
  ⟨30299, decodePositions 8 0xe07bb4ad76804abc5f577a4aa2a54bd6a96995, [8, 9]⟩,
  ⟨30303, decodePositions 7 0xf1655dec2a8af52f4ba5aa14174a814f5, [8, 9]⟩,
  ⟨30308, decodePositions 58 0x399eef1619db0db675ceceb6d9d31b29fb2c4ce5896cb0f19517b076160b41c168082cfd059f60a6cc13b382763031a60580c02cd802cb0000e00003fffe7fffaf12c5de3eb82dd70542e0a75b28cad8715a07aa5984d50f9aa1d351ee6a3d4d4791a8f134f1a67b84cb38995093274664e84c9cf1939d319aa62db4adce93dd917c3a2f7845eee8a059, [0, 1, 3, 6, 8, 9]⟩,
  ⟨30343, decodePositions 8 0x7e3c4fb101e66d3c51d1bcc436bf46c600bded, [0, 1, 8, 9]⟩,
  ⟨30366, (2 ^ 85186) ||| (2 ^ 89194) ||| (2 ^ 95326) ||| (2 ^ 96214), [0, 1, 8]⟩,
  ⟨30381, decodePositions 21 0x5f9aaa1ad54022620b0c3bd9867db06cb60b934171f82e3305b820a3fc141d80cd300da60067c00c98014d001814bb5100c9, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨30388, (2 ^ 67906) ||| (2 ^ 209026), [2, 4]⟩,
  ⟨30393, decodePositions 8 0xb971b717b6cf41d9d54aaf85542daa7e1d4e94, [4, 5]⟩,
  ⟨30396, (2 ^ 70786) ||| (2 ^ 211906), [3, 7]⟩,
  ⟨30407, decodePositions 8 0x9bd692dd5a58d9cb1a40ee041b488319986324, [2, 7]⟩,
  ⟨30470, decodePositions 12 0x896ed1298a1d74c2755836a3063960a394147054b0c6e51817c301496, [0, 1, 2, 3, 8, 9]⟩,
  ⟨30475, decodePositions 9 0x7529fe858dc5c5e807a5009c78bf4f16b80a7a0149c, [3, 6, 8]⟩,
  ⟨30480, decodePositions 20 0xe2c353feda7fd93f1427da2cf7fa9ec833cdde7970cf1e0de3c03c5fe78b3cec40dd8802d04658f3451a1809db013b2, [0, 2, 3, 4, 5, 7, 8]⟩,
  ⟨30508, (2 ^ 117274), [8]⟩,
  ⟨30513, (2 ^ 246996) ||| (2 ^ 259166) ||| (2 ^ 347796) ||| (2 ^ 359194), [8, 9]⟩,
  ⟨30533, (2 ^ 327829) ||| (2 ^ 329842) ||| (2 ^ 388309), [4, 5]⟩,
  ⟨30589, (2 ^ 10150) ||| (2 ^ 287330), [2, 7]⟩,
  ⟨30599, decodePositions 8 0x9bded2db0a58904accd7d4c4f8a95e5413c4e0, [0, 1, 8, 9]⟩,
  ⟨30614, (2 ^ 112870) ||| (2 ^ 455590), [8]⟩,
  ⟨30619, (2 ^ 25440) ||| (2 ^ 32230) ||| (2 ^ 247200) ||| (2 ^ 251509), [8, 9]⟩,
  ⟨30624, (2 ^ 84874) ||| (2 ^ 89146) ||| (2 ^ 93706) ||| (2 ^ 97414), [0, 1, 8]⟩,
  ⟨30644, decodePositions 21 0x4633987b730e2d618e8c1a0182f0d05d3e0ba4c17408295b0513e03d0c03998020d00302004fc009966974a5ce8109d014b9, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨30673, (2 ^ 122615) ||| (2 ^ 123085) ||| (2 ^ 244045) ||| (2 ^ 247238), [8, 9]⟩,
  ⟨30683, (2 ^ 289715) ||| (2 ^ 327878) ||| (2 ^ 330035) ||| (2 ^ 388358), [4, 5]⟩,
  ⟨30689, decodePositions 6 0x38255d2c2ba018c727ac2015814c6, [8, 9]⟩,
  ⟨30701, decodePositions 14 0x2f6894635279f52f1ce9e2e8bbd6262e365708ca43993e9927a623bf6c0a690039b, [0, 1, 3, 6, 8, 9]⟩,
  ⟨30709, (2 ^ 247250) ||| (2 ^ 261469) ||| (2 ^ 464603) ||| (2 ^ 475413), [8, 9]⟩,
  ⟨30727, decodePositions 8 0xb848569622cf2e59ae17e61afb5b5e6843c5dc, [0, 1, 8, 9]⟩,
  ⟨30737, (2 ^ 269409) ||| (2 ^ 327926) ||| (2 ^ 388406), [4, 5]⟩,
  ⟨30749, decodePositions 14 0x295eb500f6889730e87a1ccd4311d8391b068660a094141056bac99c591e1b1c996, [0, 1, 3, 4, 8, 9]⟩,
  ⟨30757, decodePositions 12 0xea62dd075f8f93716b7a01f940251e2cd3c54e29fec18ed80a7e01494, [0, 2, 3, 6, 8]⟩,
  ⟨30777, decodePositions 8 0x7d520f8d91e5d6bc60d737a0e55bdca5238319, [0, 1, 8, 9]⟩,
  ⟨30795, decodePositions 14 0x2f6a1501029ded718e09e7ecbc76a78c02ef6498b7595bf3290864f9a49e808efab, [0, 1, 3, 6, 8, 9]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows36_checked : fifthRows36.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows36_sound : ∀ c, RowSound 5 c (savedLayer fifthRows36 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows36_checked

def fifthRows37 : List RecordedRow := [
  ⟨30802, (2 ^ 247298) ||| (2 ^ 259297) ||| (2 ^ 464555) ||| (2 ^ 477501), [8, 9]⟩,
  ⟨30914, decodePositions 49 0x733dfe405fc586f8a59ee4e3da2dbb45af67e5ec792d8f21b17c762f7e78d6cf1ab9e34f3c67d4eb4a9d6353ab6a7564201a83a9b075260a8cc15158276504ec1e7453c65678964ef1f971252da165b0e4b40f93c8b9db963b72a76e4cedc799dae2b73e51fbc9eed93c730c56818ac43156862ac, [0, 1, 3, 6, 8, 9]⟩,
  ⟨30919, decodePositions 8 0xea0efd2ebf9a3df25337e424fb3a9e6073c5ba, [0, 1, 8, 9]⟩,
  ⟨30928, decodePositions 8 0xea827d1b6f9a55f239b7d32cf8d09e5593c58a, [0, 1, 8, 9]⟩,
  ⟨30930, decodePositions 6 0x3941bf27d778beef165cf637062ae, [2, 4, 8]⟩,
  ⟨30947, (2 ^ 247058) ||| (2 ^ 257988) ||| (2 ^ 436751) ||| (2 ^ 439428), [8, 9]⟩,
  ⟨30948, (2 ^ 5126) ||| (2 ^ 10354) ||| (2 ^ 287366) ||| (2 ^ 393394), [2, 7]⟩,
  ⟨30951, decodePositions 6 0x379a2d1ac5a00246e214176281412, [8, 9]⟩,
  ⟨31010, decodePositions 56 0xe67b1c9bd2f6ae59507b18b762cb6c595cbdd8964bb2c966587a46edc8d8911950a32a0c65408ca7b18e7a31cd462708b3891617a2c2ec585c8b0b314641e8cc3c4b46db8ed946db1f6b63eb667c6ccadd995ab32b36655cc9ddd9019b1ecb62d2ec54a98a93313c76278ac4f0d89df2d04758f3651a1c9eed8edef17c302ca74594c8b134, [0, 1, 3, 6, 8, 9]⟩,
  ⟨31015, decodePositions 8 0x9cdd12e3e65bbacb22c73e8ae6abdcb21b6e63, [0, 1, 8, 9]⟩,
  ⟨31024, decodePositions 8 0x99ce12ea965ae4cb19c752c6e8c4dc612b6e93, [0, 1, 8, 9]⟩,
  ⟨31026, decodePositions 16 0x9b70931ef25c884b5b096a412d2425a184b41873faee2e5dc39db84537052ee081dc0d3b818f, [2, 4, 5, 7]⟩,
  ⟨31062, (2 ^ 217355) ||| (2 ^ 269213) ||| (2 ^ 398795) ||| (2 ^ 450653), [2, 3, 4, 5]⟩,
  ⟨31077, decodePositions 8 0x9c49f2e4765bf1cb2806139ec092d6fb1ac747, [4, 5]⟩,
  ⟨31083, decodePositions 12 0xdb5db769cecac5d8d19b175f62e065f764b3aa966f92c914c5f9902ad, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨31090, decodePositions 8 0x9c1d12e8ca5c404b3ad753ace7efdc7e6b6473, [3, 6]⟩,
  ⟨31105, decodePositions 21 0x6d96d913411ffaa3f42c6b868ced11991a3300463398c66518cc2318fc63168c61f14a3627e344f8032bc43e1880a7680c22, [0, 1, 2, 4, 8, 9]⟩,
  ⟨31121, (2 ^ 365986) ||| (2 ^ 373366) ||| (2 ^ 379654) ||| (2 ^ 380912), [0, 1, 8, 9]⟩,
  ⟨31133, decodePositions 8 0x974472da2259344a5bf2c93a55f8ca1bf93cf7, [2, 7]⟩,
  ⟨31141, (2 ^ 212253) ||| (2 ^ 268552) ||| (2 ^ 393693) ||| (2 ^ 449992), [2, 3, 4, 7]⟩,
  ⟨31159, (2 ^ 116506) ||| (2 ^ 176986) ||| (2 ^ 217306) ||| (2 ^ 398746), [2, 3, 4, 5]⟩,
  ⟨31168, decodePositions 8 0xeb547cbd2f938bf19ff974852e52e588bcafb0, [4, 5]⟩,
  ⟨31240, decodePositions 8 0xb049d5f1daa96dd4e9799aeb2e70a5aadcb117, [0, 1, 8, 9]⟩,
  ⟨31292, decodePositions 27 0x13704e63f5cb81f96a6f2d3be5a3bcb3f3967b72cf1e59e2cb297961e12a89e500849d4393a80e0b79c09d3813970270e04c5bfe9363b217c3c2f1e85e3c0a906, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨31310, (2 ^ 111274) ||| (2 ^ 171754) ||| (2 ^ 212074), [2, 3, 4]⟩,
  ⟨31315, decodePositions 8 0x9d5512df4a5aaecb0ff7c894f8b1de48ebc4bf, [2, 7]⟩,
  ⟨31337, decodePositions 8 0x99c092e9425b444b2090ff081e11435e805a81, [0, 1, 8, 9]⟩,
  ⟨31356, decodePositions 21 0x48dce91b99231c24360c7e558fac91f4423b4046b568cebd198f63304c66028cc0118cc229284189c365e4455c81499018dc, [0, 1, 2, 7, 8, 9]⟩,
  ⟨31367, decodePositions 22 0x26443cb843969c92d3065a5ecb486966af2ab9dcf9db8b7270ebce10bdc14138211703bee075dc0eab81d37039ce072dc037b644f, [3, 5, 6, 8, 9]⟩,
  ⟨31406, decodePositions 8 0x9cf092e49e5bd34b1e34228482e7cfa339ed23, [0, 1, 8, 9]⟩,
  ⟨31418, decodePositions 10 0x2caadd8ce9b176362dfe5f5e4b3ac966f52c8560afea7803, [0, 1, 2, 4, 8, 9]⟩,
  ⟨31434, decodePositions 8 0x9d2c92dfca5b204b37d7310ae5719c5d7b6443, [3, 6]⟩,
  ⟨31464, (2 ^ 126123) ||| (2 ^ 133726) ||| (2 ^ 247083) ||| (2 ^ 255037), [0, 1]⟩,
  ⟨31480, (2 ^ 347799) ||| (2 ^ 350086) ||| (2 ^ 468520) ||| (2 ^ 468759), [0, 1]⟩,
  ⟨31518, decodePositions 21 0x6dfb4a519541cd24bd2c8f3191d7923762454847cee8f9d91e36234db468fe8cbb3196b632d1465a08c5a1147c159651290a, [0, 1, 4, 5, 8, 9]⟩,
  ⟨31533, decodePositions 22 0x26dd3cb58b96a292d1865a2ecb456965ef2aa1dcf8538c0370dcee1479c137b825270482e08ddc11ab82337045ce07edc067b64af, [3, 6, 7, 8, 9]⟩,
  ⟨31548, decodePositions 21 0x497b1927051d82234ec469168cbcd1968231bfc63768c67f18c263169462d08a3fb13d9a27904141d504a48ee7519c90f892, [0, 1, 2, 4, 8, 9]⟩,
  ⟨31559, (2 ^ 366034) ||| (2 ^ 375896) ||| (2 ^ 377566) ||| (2 ^ 378382), [0, 1, 8, 9]⟩,
  ⟨31567, decodePositions 12 0xdbf0b71fb6e33d5c670b6683307865c224b84296b1ad41e5597c90745, [3, 4, 7]⟩,
  ⟨31576, decodePositions 12 0xb8cf36d336d9a15b33897e532e1165ac64b58a8301acf504d9c09048d, [2, 3, 5]⟩,
  ⟨31578, decodePositions 58 0x3408568100bf1437dddefbb95e52fbca5578e2ef1c3de386bc70978e0af1c0de223bc43d76d56ecd9dd9aeb2cdb6532aca6058af1a9d6953abe5d66cb299962692c4be376ec6c0c8d81519502329f463d88c7ad189de3139c62728c4e1189ba3136c519189d8113af9b796b6d8a6db00d8ec593b89ec743d8de3de245d868b2d9162e82c5bc2d0505a00, [0, 1, 3, 6, 8, 9]⟩,
  ⟨31678, decodePositions 8 0xd8067acd2f479a681159cf672e1a25b5a4b155, [0, 1, 8, 9]⟩,
  ⟨31709, decodePositions 8 0xab03b559d6aa7ad54ed0c24a184502f3305cfd, [0, 1, 8, 9]⟩,
  ⟨31717, (2 ^ 50445) ||| (2 ^ 57989) ||| (2 ^ 309205) ||| (2 ^ 309403), [8, 9]⟩,
  ⟨31751, decodePositions 8 0x972612dd525b66ca4542c06a57ef4ab7814214, [0, 1, 8, 9]⟩,
  ⟨31808, (2 ^ 185675) ||| (2 ^ 197315) ||| (2 ^ 248646) ||| (2 ^ 259108), [0, 1]⟩,
  ⟨31822, decodePositions 8 0x9720b2dda65b7b4a55470e5ae1bcdc2e7b729b, [0, 1, 8, 9]⟩,
  ⟨31827, (2 ^ 287682) ||| (2 ^ 388482), [2, 4]⟩,
  ⟨31834, decodePositions 8 0xab0695558eaa1a550027481ee79bdbe71b7bb4, [4, 5]⟩,
  ⟨31838, decodePositions 6 0x28cf0d060a682c24688416f081a0a, [2, 3, 4, 7]⟩,
  ⟨31843, decodePositions 8 0x9b2232dd525ba54b1b0428a27dbacfb6f9ecf0, [2, 7]⟩,
  ⟨31875, (2 ^ 142631) ||| (2 ^ 147939) ||| (2 ^ 203111) ||| (2 ^ 289059), [3, 6]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows37_checked : fifthRows37.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows37_sound : ∀ c, RowSound 5 c (savedLayer fifthRows37 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows37_checked

def fifthRows38 : List RecordedRow := [
  ⟨31884, (2 ^ 168007) ||| (2 ^ 287519), [2, 7]⟩,
  ⟨31907, decodePositions 5 0x506368d16cadaed33fda4176, [4, 5]⟩,
  ⟨31908, (2 ^ 131326) ||| (2 ^ 138807) ||| (2 ^ 349430) ||| (2 ^ 349814), [8, 9]⟩,
  ⟨31919, decodePositions 7 0x1b80d9e65e3ccb479678f2cd1481b01a36, [8, 9]⟩,
  ⟨31921, (2 ^ 67282), [2]⟩,
  ⟨31926, (2 ^ 77302) ||| (2 ^ 218422), [3, 5]⟩,
  ⟨31937, decodePositions 8 0xaaddf5554aaa6b54e7c99bc33365a5cb7cb0fc, [2, 7]⟩,
  ⟨31941, decodePositions 8 0xaf8ed578caaa1bd54109936f2dade5b484b336, [4, 5]⟩,
  ⟨31970, (2 ^ 167884) ||| (2 ^ 208204) ||| (2 ^ 328198) ||| (2 ^ 329164), [4, 5]⟩,
  ⟨31975, decodePositions 6 0x2f3ff241d246dfc3eff80d4900fbe, [0, 1]⟩,
  ⟨31984, (2 ^ 309202) ||| (2 ^ 314878), [0, 1]⟩,
  ⟨32008, decodePositions 8 0xaadc75564eaaa955526972c72e04e586f4b067, [0, 1, 8, 9]⟩,
  ⟨32020, (2 ^ 328724) ||| (2 ^ 329096), [3]⟩,
  ⟨32031, (2 ^ 147656) ||| (2 ^ 152650) ||| (2 ^ 268616) ||| (2 ^ 288776), [2, 7]⟩,
  ⟨32046, (2 ^ 107878) ||| (2 ^ 450598), [8]⟩,
  ⟨32053, (2 ^ 112389) ||| (2 ^ 289074), [2, 7]⟩,
  ⟨32061, (2 ^ 187920) ||| (2 ^ 193528) ||| (2 ^ 349200) ||| (2 ^ 349798), [8, 9]⟩,
  ⟨32098, decodePositions 8 0xaae4355922aa5c554346f870deed1b93ab70eb, [0, 1, 8, 9]⟩,
  ⟨32116, decodePositions 8 0xaaff1555caaa4c553c23c416786fcf00b1dead, [3, 6]⟩,
  ⟨32121, decodePositions 7 0x119e09e6fa3cc3c79758f2811971901ab2, [2, 3, 4, 8, 9]⟩,
  ⟨32124, decodePositions 12 0xa0c8f3f22a404bc6b1d8d42f1a7b6346cc56678ac7b1545d20c3a37ca, [0, 1, 4, 8, 9]⟩,
  ⟨32135, (2 ^ 44554) ||| (2 ^ 49568) ||| (2 ^ 49894), [0, 1, 9]⟩,
  ⟨32136, (2 ^ 142569) ||| (2 ^ 147893) ||| (2 ^ 203049) ||| (2 ^ 289013), [3, 6]⟩,
  ⟨32144, (2 ^ 66164) ||| (2 ^ 208373) ||| (2 ^ 328244) ||| (2 ^ 329333), [4, 5]⟩,
  ⟨32183, decodePositions 8 0x971552dc825b484a4cd5d256b7a816f082d44d, [0, 1, 8, 9]⟩,
  ⟨32193, (2 ^ 289046), [5]⟩,
  ⟨32198, (2 ^ 167946) ||| (2 ^ 268437) ||| (2 ^ 328917) ||| (2 ^ 329226), [3, 6]⟩,
  ⟨32210, decodePositions 8 0xbe41941732791dbd4b07959252c4ca09c8f27b, [0, 1, 3, 4, 6]⟩,
  ⟨32219, (2 ^ 427247) ||| (2 ^ 427605) ||| (2 ^ 428173) ||| (2 ^ 428248), [0, 8, 9]⟩,
  ⟨32223, decodePositions 8 0xdbfb54233683cbd065fa0a4b1a769970b29096, [0, 1, 2, 4, 8, 9]⟩,
  ⟨32226, decodePositions 8 0x96e352dc325afc4ac1170bf4e1355c265b687b, [3, 6]⟩,
  ⟨32256, decodePositions 6 0x273914b73a444c47c9e8f4009d955, [0, 1]⟩,
  ⟨32269, (2 ^ 287414) ||| (2 ^ 327734) ||| (2 ^ 329210) ||| (2 ^ 389690), [2, 7]⟩,
  ⟨32276, (2 ^ 64449) ||| (2 ^ 387009), [0]⟩,
  ⟨32285, (2 ^ 67037) ||| (2 ^ 203243) ||| (2 ^ 288797) ||| (2 ^ 384683), [3, 6]⟩,
  ⟨32300, decodePositions 6 0x36d70d059da04c2cb475206ea3da1, [4, 5]⟩,
  ⟨32308, decodePositions 8 0xd0c33a1846aa3bd547565a70903e11bcd0fc9a, [0, 1]⟩,
  ⟨32313, (2 ^ 308984) ||| (2 ^ 319544) ||| (2 ^ 367066) ||| (2 ^ 378934), [0, 1]⟩,
  ⟨32322, (2 ^ 287609) ||| (2 ^ 327929) ||| (2 ^ 329144) ||| (2 ^ 448889), [2, 7]⟩,
  ⟨32344, (2 ^ 288812) ||| (2 ^ 329132) ||| (2 ^ 334353) ||| (2 ^ 394833), [2, 7]⟩,
  ⟨32347, (2 ^ 107372) ||| (2 ^ 329008) ||| (2 ^ 329132) ||| (2 ^ 449968), [3, 6]⟩,
  ⟨32360, (2 ^ 349262) ||| (2 ^ 349887) ||| (2 ^ 464687) ||| (2 ^ 470847), [8, 9]⟩,
  ⟨32362, (2 ^ 288782) ||| (2 ^ 329102) ||| (2 ^ 339286) ||| (2 ^ 399766), [4, 5]⟩,
  ⟨32374, (2 ^ 167822) ||| (2 ^ 268622), [9]⟩,
  ⟨32409, (2 ^ 5754) ||| (2 ^ 16929) ||| (2 ^ 287994) ||| (2 ^ 449274), [4, 5]⟩,
  ⟨32474, decodePositions 52 0xe67b7ca26f937bf14afdb33fb44c7413968271d04dba09a2a7f054fdfa9fb753f663625c63db8c7ab18e7631ccc4fef89fd30537e0638bd19b78cb6f12ddd937ae2515a35ab411563cca8b1f3db407b67cf6cd9ed9932ce256244a3f69468527bb24274484e68f92d1f2523e3b47c748eded0b6e416dc42db685b68, [0, 1, 3, 6, 8, 9]⟩,
  ⟨32479, (2 ^ 117045) ||| (2 ^ 177525) ||| (2 ^ 267811) ||| (2 ^ 449251), [3, 6]⟩,
  ⟨32488, (2 ^ 112701) ||| (2 ^ 173181) ||| (2 ^ 267715) ||| (2 ^ 449155), [3, 6]⟩,
  ⟨32534, decodePositions 8 0x7bd74f74bde4d13c6df5f60abb7957171ac9c3, [3, 6]⟩,
  ⟨32539, decodePositions 10 0x2fb31cb397966632cc7a4fb79021f178342eecc5dd08aac3, [0, 1, 2, 4, 8, 9]⟩,
  ⟨32549, (2 ^ 287658) ||| (2 ^ 388458), [2, 4]⟩,
  ⟨32552, decodePositions 5 0x52ee3a03a4d598c9791815d2, [2, 3, 4, 5]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows38_checked : fifthRows38.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows38_sound : ∀ c, RowSound 5 c (savedLayer fifthRows38 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows38_checked

def fifthRows39 : List RecordedRow := [
  ⟨32557, decodePositions 8 0xaaf4754452a7f554f3018b6a315bc5d318b1f0, [2, 7]⟩,
  ⟨32566, decodePositions 8 0xd46b9a64ef4c97e8f34995b92dad2599a4b312, [4, 5]⟩,
  ⟨32622, decodePositions 6 0x35b106a4b7aa245542f8203301604, [2, 8, 9]⟩,
  ⟨32637, decodePositions 9 0x6dae282b7cf1d71e35a305265a41cb1b3c0b31015fe, [0, 3, 6, 8, 9]⟩,
  ⟨32642, (2 ^ 188223) ||| (2 ^ 188823) ||| (2 ^ 248703) ||| (2 ^ 249303), [2, 4, 5, 7]⟩,
  ⟨32658, decodePositions 56 0xd271da4e1ecf6d59ea0b3d3162bbaa7f054fd8965352c982592c49eae82d0505a020a8d41518829c30537e0a6ec14dc829b50536606374099e81339005aa00974012c7001ce001dbfe9b6f2f52a6ea54b949e6a93cb52792a4f2149e3293c552726a4e294177a82e6505669debd3b23a763e3ec9c7d91c5da70bb47176262a9bc31f0063d8, [0, 1, 3, 6, 8, 9]⟩,
  ⟨32669, (2 ^ 173434) ||| (2 ^ 267498) ||| (2 ^ 327978) ||| (2 ^ 334714), [3, 6]⟩,
  ⟨32716, decodePositions 6 0x28443d02034878e8f50ccfe1908c7, [2, 7]⟩,
  ⟨32745, (2 ^ 178271) ||| (2 ^ 287696), [4, 5]⟩,
  ⟨32770, (2 ^ 67926) ||| (2 ^ 269526) ||| (2 ^ 328292) ||| (2 ^ 330006), [2, 7]⟩,
  ⟨32788, decodePositions 7 0x1bcddb5b13ea4b0aa23d543092b1b1a024, [3, 4, 6, 8, 9]⟩,
  ⟨32793, decodePositions 6 0x1e38a3c6fc5e76cb49b9462f19fc2, [0, 3, 6, 8, 9]⟩,
  ⟨32809, decodePositions 16 0xda475a0e3341b8e8349d0607797eaa89555115aa13d5421e0b0c329d850774680600b2c00dba, [0, 1, 3, 6, 8, 9]⟩,
  ⟨32825, (2 ^ 43834) ||| (2 ^ 54934) ||| (2 ^ 308120) ||| (2 ^ 314756), [0, 1]⟩,
  ⟨32863, decodePositions 6 0x1e6f2bca0d78d0cf19985d328b68d, [8, 9]⟩,
  ⟨32876, (2 ^ 308010) ||| (2 ^ 308078), [8, 9]⟩,
  ⟨32886, (2 ^ 5526) ||| (2 ^ 16390) ||| (2 ^ 177670) ||| (2 ^ 267606), [3, 6]⟩,
  ⟨32906, decodePositions 8 0x7d13ef9bb9e5673c6af5ef62bc9357189acafb, [3, 6]⟩,
  ⟨32922, decodePositions 12 0xdb45f2cd865983cb2ee93e7f190bd98e99a813178862efa85de88aaf3, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨32938, (2 ^ 173387) ||| (2 ^ 267620) ||| (2 ^ 328100) ||| (2 ^ 334667), [3, 6]⟩,
  ⟨32944, (2 ^ 207140) ||| (2 ^ 328100) ||| (2 ^ 329905), [2, 7]⟩,
  ⟨32957, (2 ^ 184713) ||| (2 ^ 188784) ||| (2 ^ 348151) ||| (2 ^ 350064), [0, 1]⟩,
  ⟨32960, (2 ^ 247447) ||| (2 ^ 257907) ||| (2 ^ 426729) ||| (2 ^ 439347), [0, 1]⟩,
  ⟨32980, decodePositions 14 0x36905683bcd06f3a0d074199d5117aa1f554216a83741588507148f4211a6519f88, [0, 1, 3, 6, 8, 9]⟩,
  ⟨32985, (2 ^ 43786) ||| (2 ^ 57166) ||| (2 ^ 307976) ||| (2 ^ 321200), [0, 1]⟩,
  ⟨33068, decodePositions 19 0x1cc34b8a5964493c89198cfbf19f6e33e8c67cb8a1cf14365966ea02b740565e32a2c6322a0a82a9b80aad01556, [0, 3, 6, 8, 9]⟩,
  ⟨33103, (2 ^ 5480) ||| (2 ^ 16293) ||| (2 ^ 177573) ||| (2 ^ 267560), [3, 6]⟩,
  ⟨33104, (2 ^ 17075) ||| (2 ^ 287732) ||| (2 ^ 400115), [4, 5]⟩,
  ⟨33127, (2 ^ 64809) ||| (2 ^ 387369), [0]⟩,
  ⟨33136, decodePositions 6 0x2671b4b9360ff6c1aad82fd484fdd, [0, 1]⟩,
  ⟨33148, (2 ^ 100845) ||| (2 ^ 141165) ||| (2 ^ 148194) ||| (2 ^ 269154), [4, 5]⟩,
  ⟨33153, (2 ^ 2565) ||| (2 ^ 7172) ||| (2 ^ 103365) ||| (2 ^ 269252), [4, 5]⟩,
  ⟨33158, decodePositions 14 0x3776ec1af77dbe2f586de603bc9d95226e6d074bc7a9664d2c862573b4152e81b37, [2, 5]⟩,
  ⟨33163, decodePositions 12 0xdbf0f7e8b66d00cb8779708f2e10634c3a97ed18fba301745fb68bf69, [3, 4, 7]⟩,
  ⟨33242, decodePositions 8 0xb573b6447ec7cdd8b4779914f1b41dc4fbb71b, [4, 5]⟩,
  ⟨33258, (2 ^ 67530) ||| (2 ^ 109533) ||| (2 ^ 170013) ||| (2 ^ 289290), [2, 3, 4, 5]⟩,
  ⟨33313, decodePositions 8 0xaaf6555b62ab01553783c1d677dfceeeb1dd8d, [3, 6]⟩,
  ⟨33318, decodePositions 10 0x2454fc6a118d1bf1a30633ccc56438aa5f154440db9811c2, [0, 1, 8, 9]⟩,
  ⟨33329, decodePositions 7 0x17ce09e6f63cc4479768f27f0849901cf2, [2, 3, 4, 8, 9]⟩,
  ⟨33333, (2 ^ 44866) ||| (2 ^ 49570) ||| (2 ^ 49606) ||| (2 ^ 49868), [0, 1, 8, 9]⟩,
  ⟨33344, (2 ^ 2806) ||| (2 ^ 7076) ||| (2 ^ 164086) ||| (2 ^ 446326), [2, 3, 5]⟩,
  ⟨33358, decodePositions 10 0x359abe97d3d2139a3ca28401507a1797b8f29a00e0101ba1, [2, 4, 5, 7, 8]⟩,
  ⟨33368, (2 ^ 2710) ||| (2 ^ 6846) ||| (2 ^ 289086), [4, 5]⟩,
  ⟨33383, decodePositions 8 0x970152dfe25be94a3297ac7cf2f29e5dc3c261, [0, 1, 8, 9]⟩,
  ⟨33412, (2 ^ 329420) ||| (2 ^ 329792), [3]⟩,
  ⟨33419, (2 ^ 141322) ||| (2 ^ 147980) ||| (2 ^ 268940) ||| (2 ^ 289100), [4, 5]⟩,
  ⟨33446, decodePositions 8 0x9bded2e05e5b49ca3ff7d3acfa151e5ebbca53, [4, 5]⟩,
  ⟨33451, (2 ^ 109630) ||| (2 ^ 170110) ||| (2 ^ 210430) ||| (2 ^ 391870), [2, 3, 4, 5]⟩,
  ⟨33461, decodePositions 6 0x259f84b3cc798d0f2e49e3d83c78c, [8, 9]⟩,
  ⟨33472, (2 ^ 71470) ||| (2 ^ 268976) ||| (2 ^ 289136) ||| (2 ^ 454510), [2, 4]⟩,
  ⟨33478, decodePositions 6 0x25c0e4b6a87e56cfa8b1e5ee3ca68, [8, 9]⟩,
  ⟨33491, (2 ^ 168451) ||| (2 ^ 269586) ||| (2 ^ 329731) ||| (2 ^ 330066), [3, 6]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows39_checked : fifthRows39.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows39_sound : ∀ c, RowSound 5 c (savedLayer fifthRows39 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows39_checked


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
