module

public import Rubik.OddHTMRoutedPhaseTraceFour
public import Rubik.OddHTMRoutedPhaseSparse

/-! Check a batch of saved corner rows at radius 5. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def fifthRows8 : List RecordedRow := [
  ⟨6858, (2 ^ 72255) ||| (2 ^ 210600) ||| (2 ^ 334335), [4, 5]⟩,
  ⟨6861, (2 ^ 143923) ||| (2 ^ 152895) ||| (2 ^ 213375) ||| (2 ^ 285043), [3, 6]⟩,
  ⟨6950, decodePositions 17 0x71131a71634689674f94e9f0996c732d896158aa4254e7e26df94751d0ea341975032e90265882e25, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨6955, (2 ^ 334372), [4]⟩,
  ⟨6961, (2 ^ 359) ||| (2 ^ 11837) ||| (2 ^ 213437) ||| (2 ^ 282599), [3, 6]⟩,
  ⟨6987, decodePositions 13 0x749d9e8323ced1396e2606948f9a4956512ac9187852ce7457e188d4a02e52, [0, 1, 2, 4, 5, 7, 8]⟩,
  ⟨6994, (2 ^ 299713) ||| (2 ^ 394901), [3]⟩,
  ⟨7029, decodePositions 5 0x51904a20dc9511125d711944, [4, 5]⟩,
  ⟨7044, (2 ^ 173044) ||| (2 ^ 292649), [2, 7]⟩,
  ⟨7094, decodePositions 14 0x3b04bf604fec04fd7d6f12a5d390ba329b26e2da066af23d5e42cbc82978e89198d, [0, 1, 3, 6, 8, 9]⟩,
  ⟨7099, (2 ^ 247154) ||| (2 ^ 253517) ||| (2 ^ 464699) ||| (2 ^ 483403), [8, 9]⟩,
  ⟨7105, (2 ^ 10319) ||| (2 ^ 11621) ||| (2 ^ 292559) ||| (2 ^ 453839), [2, 7]⟩,
  ⟨7133, (2 ^ 82169) ||| (2 ^ 92331) ||| (2 ^ 432421) ||| (2 ^ 435051), [0, 1]⟩,
  ⟨7136, (2 ^ 353225) ||| (2 ^ 354504) ||| (2 ^ 473893) ||| (2 ^ 475464), [0, 1]⟩,
  ⟨7153, decodePositions 6 0x362a1205be40b0a78c68eca29b701, [0, 1, 2, 4]⟩,
  ⟨7169, decodePositions 9 0x6c2dbd752daaf1351c347bbe2328a1ef0827c102d05, [0, 1, 3, 6, 8]⟩,
  ⟨7203, (2 ^ 10785) ||| (2 ^ 11166) ||| (2 ^ 71265) ||| (2 ^ 394206), [3, 6]⟩,
  ⟨7223, (2 ^ 8394) ||| (2 ^ 11160) ||| (2 ^ 273240), [4, 5]⟩,
  ⟨7252, (2 ^ 11178) ||| (2 ^ 12274) ||| (2 ^ 72754) ||| (2 ^ 212778), [2, 7]⟩,
  ⟨7259, (2 ^ 97128) ||| (2 ^ 100494) ||| (2 ^ 426256) ||| (2 ^ 439848), [8, 9]⟩,
  ⟨7263, decodePositions 6 0x29cc7518dd8593aa8b7426c702cdd, [8, 9]⟩,
  ⟨7281, decodePositions 8 0xd67a7ace8355276a0d01d5d4383646dc98db60, [0, 1, 8, 9]⟩,
  ⟨7301, decodePositions 11 0x1812209a9a93409264d24c4f4951c91721227aa3c6e4162402a69, [0, 1, 3, 8, 9]⟩,
  ⟨7304, decodePositions 8 0xd7abfacd6b599fe9f1a12222217403d3e07a77, [3, 6]⟩,
  ⟨7309, (2 ^ 313669) ||| (2 ^ 313736) ||| (2 ^ 320480) ||| (2 ^ 322279), [0, 1, 8, 9]⟩,
  ⟨7318, decodePositions 8 0xc1ea148c428bde188762fa545c828b35f117fc, [2, 3, 4, 8, 9]⟩,
  ⟨7332, decodePositions 8 0x7bae2f754dede1bd8db1c6f438b0464218c55b, [0, 1, 8, 9]⟩,
  ⟨7370, (2 ^ 71104) ||| (2 ^ 212959) ||| (2 ^ 292864), [3, 6]⟩,
  ⟨7374, (2 ^ 5610) ||| (2 ^ 11161) ||| (2 ^ 106410) ||| (2 ^ 388650), [2, 7]⟩,
  ⟨7397, decodePositions 5 0x51ca5a30491ea90185282c24, [2, 3, 7]⟩,
  ⟨7400, decodePositions 8 0xd6f0daddd3519de8f13195f6327c464e98b6d3, [4, 5]⟩,
  ⟨7405, decodePositions 8 0xd20a1a305b4519e897f19c4a316c458f98b13f, [2, 7]⟩,
  ⟨7414, decodePositions 6 0x2fcb651871a1a591beb016388212c, [2, 3, 4, 5]⟩,
  ⟨7420, (2 ^ 11396) ||| (2 ^ 455080), [5]⟩,
  ⟨7430, decodePositions 6 0x3899e53abca30fc761f0275e02c7e, [8, 9]⟩,
  ⟨7435, (2 ^ 246975) ||| (2 ^ 253310) ||| (2 ^ 428415) ||| (2 ^ 435416), [8, 9]⟩,
  ⟨7445, (2 ^ 186290) ||| (2 ^ 192299) ||| (2 ^ 249246) ||| (2 ^ 253254), [0, 1]⟩,
  ⟨7453, decodePositions 8 0xbaeb17413adb2b5b6441c62438bd8648b8c63f, [0, 1, 8, 9]⟩,
  ⟨7546, decodePositions 8 0xd6a01acf7754ea6a0fbb7b296d52ada95db4bb, [0, 1, 8, 9]⟩,
  ⟨7565, (2 ^ 11395) ||| (2 ^ 12489) ||| (2 ^ 72969) ||| (2 ^ 274569), [2, 7]⟩,
  ⟨7574, decodePositions 8 0xa74294622216243ff127fe1cf7639eec51d7d4, [8, 9]⟩,
  ⟨7579, (2 ^ 31560) ||| (2 ^ 40148) ||| (2 ^ 432472) ||| (2 ^ 432796), [8, 9]⟩,
  ⟨7608, (2 ^ 212767) ||| (2 ^ 293407), [1]⟩,
  ⟨7628, decodePositions 6 0x6b420c8bc10f881e97c3cfe04f0f, [0, 1]⟩,
  ⟨7630, (2 ^ 8310) ||| (2 ^ 11425) ||| (2 ^ 71905) ||| (2 ^ 209910), [4, 5]⟩,
  ⟨7633, (2 ^ 11491) ||| (2 ^ 11801) ||| (2 ^ 72281) ||| (2 ^ 172771), [4, 5]⟩,
  ⟨7647, (2 ^ 11438) ||| (2 ^ 14394), [3]⟩,
  ⟨7659, (2 ^ 10736) ||| (2 ^ 11227) ||| (2 ^ 71216) ||| (2 ^ 394267), [3, 6]⟩,
  ⟨7663, (2 ^ 11450) ||| (2 ^ 293690) ||| (2 ^ 388556), [2, 7]⟩,
  ⟨7682, (2 ^ 293526) ||| (2 ^ 394326), [2, 4]⟩,
  ⟨7691, decodePositions 8 0xd7479ae8c3530fe9bffb9bf9737c2e664d9fca, [2, 7]⟩,
  ⟨7695, decodePositions 6 0x28c755024a680d4464a816750164a, [2, 3, 4, 7]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows8_checked : fifthRows8.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows8_sound : ∀ c, RowSound 5 c (savedLayer fifthRows8 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows8_checked

def fifthRows9 : List RecordedRow := [
  ⟨7698, decodePositions 8 0x19762318545e210bb5b0f9e21ec343d6b07755, [4, 5]⟩,
  ⟨7710, decodePositions 8 0xd68f3ad1075588ea12944d2686d3d02a620509, [0, 1, 8, 9]⟩,
  ⟨7725, (2 ^ 49625) ||| (2 ^ 49805) ||| (2 ^ 313657) ||| (2 ^ 322291), [8, 9]⟩,
  ⟨7729, decodePositions 7 0x1a855750a6d6797acf2b1ed60166c02b96, [0, 1]⟩,
  ⟨7745, (2 ^ 45322) ||| (2 ^ 51478) ||| (2 ^ 229040) ||| (2 ^ 233240), [0, 1]⟩,
  ⟨7751, (2 ^ 71701) ||| (2 ^ 109388), [4, 5]⟩,
  ⟨7756, (2 ^ 72826) ||| (2 ^ 112292), [2, 7]⟩,
  ⟨7766, (2 ^ 11486) ||| (2 ^ 14226) ||| (2 ^ 175506) ||| (2 ^ 273566), [3, 6]⟩,
  ⟨7837, decodePositions 8 0xec19fd6b6fac85f58df1c69638c7c64390c52d, [0, 1, 8, 9]⟩,
  ⟨7853, (2 ^ 11240) ||| (2 ^ 11632) ||| (2 ^ 72112) ||| (2 ^ 212840), [4, 5]⟩,
  ⟨7855, (2 ^ 11389) ||| (2 ^ 14132) ||| (2 ^ 114932) ||| (2 ^ 454909), [3, 6]⟩,
  ⟨7875, (2 ^ 11024) ||| (2 ^ 11228) ||| (2 ^ 152348) ||| (2 ^ 293468), [0, 1]⟩,
  ⟨7882, (2 ^ 51344) ||| (2 ^ 57140), [0, 1]⟩,
  ⟨7895, (2 ^ 273302) ||| (2 ^ 388472), [2, 7]⟩,
  ⟨7898, decodePositions 6 0x39fb773b375de1abb778161782921, [0, 1, 4]⟩,
  ⟨7907, (2 ^ 353978) ||| (2 ^ 353995) ||| (2 ^ 359729) ||| (2 ^ 362610), [1, 8, 9]⟩,
  ⟨7911, decodePositions 18 0x33803e6ff9cd817997a732f065bf7cb7c39478728e864e88c605f8b0b312f942bba3aee4460e826d902bfa, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨7914, decodePositions 8 0xb80d76f66adad7db53119ef433c1463508c53d, [3, 6]⟩,
  ⟨7925, (2 ^ 2169) ||| (2 ^ 12054) ||| (2 ^ 173334) ||| (2 ^ 445689), [2, 7]⟩,
  ⟨7926, (2 ^ 258) ||| (2 ^ 19082), [0, 8]⟩,
  ⟨7933, (2 ^ 12198) ||| (2 ^ 19809) ||| (2 ^ 120609) ||| (2 ^ 274278), [2, 7]⟩,
  ⟨7941, decodePositions 11 0x1a57ff4adbe95b0d2b5da56613344255ea11c88166501fa402eaa, [3, 6, 7, 8]⟩,
  ⟨7946, (2 ^ 28482) ||| (2 ^ 32071) ||| (2 ^ 253831) ||| (2 ^ 255064), [8, 9]⟩,
  ⟨7962, (2 ^ 109122) ||| (2 ^ 451842), [8]⟩,
  ⟨7971, decodePositions 6 0xed9b1dacf11c581f4f0173d002b7, [4, 8, 9]⟩,
  ⟨7978, decodePositions 7 0x1d387fa6dbf15f7e07d90b8f0bd37174c6, [0, 3, 6, 8, 9]⟩,
  ⟨8020, (2 ^ 173216) ||| (2 ^ 274016), [9]⟩,
  ⟨8025, (2 ^ 20892) ||| (2 ^ 32096) ||| (2 ^ 464412) ||| (2 ^ 474353), [8, 9]⟩,
  ⟨8035, (2 ^ 11934) ||| (2 ^ 14333) ||| (2 ^ 72414) ||| (2 ^ 274014), [4, 5]⟩,
  ⟨8076, (2 ^ 12067) ||| (2 ^ 20026) ||| (2 ^ 274147) ||| (2 ^ 294307), [2, 7]⟩,
  ⟨8088, (2 ^ 112879), [2]⟩,
  ⟨8108, decodePositions 10 0x399cbf328fe31c7c4fdd33b0a566e0a8c613ddc201082f2e, [0, 2, 4, 5, 7]⟩,
  ⟨8116, (2 ^ 2363) ||| (2 ^ 12092) ||| (2 ^ 445883), [2]⟩,
  ⟨8126, (2 ^ 248403) ||| (2 ^ 254010) ||| (2 ^ 429843) ||| (2 ^ 430436), [8, 9]⟩,
  ⟨8131, decodePositions 5 0x51b3aa1ae86acd0179d02174, [8, 9]⟩,
  ⟨8138, (2 ^ 112819) ||| (2 ^ 173299) ||| (2 ^ 262673) ||| (2 ^ 444113), [3, 6]⟩,
  ⟨8152, decodePositions 16 0xebd9dd7b33aef07170cd829db012f3b5fce8ce9d198ff239fdd03b4cc1d21c3a4304ca584fbf, [0, 1, 2, 4, 5, 7, 8]⟩,
  ⟨8154, (2 ^ 106433) ||| (2 ^ 166913) ||| (2 ^ 273979) ||| (2 ^ 455419), [3, 6]⟩,
  ⟨8174, decodePositions 11 0x1d7a7baf1f75de4e690dc5d62961c51ae87f974fc4e8201c02ee8, [0, 3, 6, 8]⟩,
  ⟨8179, decodePositions 12 0x896ff12dda1f57c2aa1828e501e0e0296c039252e8c6ac18177302146, [0, 1, 2, 3, 8, 9]⟩,
  ⟨8184, (2 ^ 175324) ||| (2 ^ 457564), [2, 4]⟩,
  ⟨8204, decodePositions 9 0x52c51a35fcf4159e823267914ac7c5a7fc42ce04f18, [0, 2, 4, 5, 7, 8]⟩,
  ⟨8233, decodePositions 7 0x1b6b9b4613e8bc0af63d5a6c8177a01666, [3, 4, 8, 9]⟩,
  ⟨8249, decodePositions 10 0x3826f42eb27e2b8fadd17fcc2fede5fd08b6c98202f02ef2, [0, 3, 6, 8, 9]⟩,
  ⟨8261, decodePositions 10 0x346d068c98d18e1a3132963551b1778f60f1e30203502f17, [2, 4, 5, 7, 8]⟩,
  ⟨8269, decodePositions 6 0x3890f2c39e4e9bc9596026cf02f18, [2, 3, 4, 7]⟩,
  ⟨8282, (2 ^ 480) ||| (2 ^ 12067) ||| (2 ^ 112867) ||| (2 ^ 444000), [3, 6]⟩,
  ⟨8309, decodePositions 6 0x29616d1bb34ceda95bcc201682fb3, [2, 4, 8, 9]⟩,
  ⟨8310, decodePositions 8 0xe0793a36274672e8ce1d19bb0b9ad0c029e2f5, [0, 4, 7, 8]⟩,
  ⟨8317, decodePositions 15 0x1d79b7af32f5de8e2d69c14361789bfc567f856f47e95b46a67cd4ad266e44c204682f53, [0, 2, 3, 4, 6, 8]⟩,
  ⟨8325, decodePositions 8 0xe080b56bf6ad2ad5a53ab4a30b8bcb4d584f5d, [0, 2, 5, 8]⟩,
  ⟨8332, (2 ^ 213511) ||| (2 ^ 445835), [2, 7]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows9_checked : fifthRows9.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows9_sound : ∀ c, RowSound 5 c (savedLayer fifthRows9 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows9_checked

def fifthRows10 : List RecordedRow := [
  ⟨8355, decodePositions 6 0x28de5cef5685f16a972c17e580356, [8, 9]⟩,
  ⟨8362, (2 ^ 429708) ||| (2 ^ 430631) ||| (2 ^ 464534) ||| (2 ^ 470028), [8, 9]⟩,
  ⟨8377, (2 ^ 1613) ||| (2 ^ 11995) ||| (2 ^ 283853) ||| (2 ^ 445133), [4, 5]⟩,
  ⟨8403, (2 ^ 445277), [4]⟩,
  ⟨8412, (2 ^ 12188) ||| (2 ^ 274268), [3, 6]⟩,
  ⟨8425, (2 ^ 12235) ||| (2 ^ 14381) ||| (2 ^ 215981) ||| (2 ^ 274315), [4, 5]⟩,
  ⟨8453, decodePositions 6 0x217b4256e845fee6e5a017d4008b7, [2, 3, 4, 7]⟩,
  ⟨8461, decodePositions 10 0x3953bf29f3e3c9fc6fdf46d168cf7d198da31cc204d02fa7, [0, 2, 4, 7, 8]⟩,
  ⟨8474, decodePositions 8 0x85d4efc4e5efdb98dd92b9424faf4177380419, [8, 9]⟩,
  ⟨8488, decodePositions 14 0x382876b5ecd60c9abebf404c52c8ea36a50bc4952a91ca4e110e413f18204702f52, [2, 4, 5, 7, 8, 9]⟩,
  ⟨8490, decodePositions 8 0xe690bc5d677310b04695e74ea92dc175b821a1, [8, 9]⟩,
  ⟨8529, (2 ^ 30360) ||| (2 ^ 32228) ||| (2 ^ 473880) ||| (2 ^ 475759), [0, 1]⟩,
  ⟨8543, (2 ^ 248760) ||| (2 ^ 253914) ||| (2 ^ 430200) ||| (2 ^ 435416), [0, 1]⟩,
  ⟨8563, (2 ^ 5504) ||| (2 ^ 11995) ||| (2 ^ 166784) ||| (2 ^ 274075), [3, 6]⟩,
  ⟨8569, decodePositions 12 0xe207fc3caf81b7eef61d9887b27b764296c850549706e1e0175c003bf, [0, 1, 2, 3, 8, 9]⟩,
  ⟨8585, decodePositions 10 0x3af4bf34dfa575546ad9fdfe3fbf47e15081ce01fd502eb6, [3, 4, 6, 8]⟩,
  ⟨8597, (2 ^ 1505) ||| (2 ^ 12032) ||| (2 ^ 173312) ||| (2 ^ 445025), [4, 5]⟩,
  ⟨8598, decodePositions 7 0x19cb5f38c9e674accc99958231f4163e6f, [0, 7, 8]⟩,
  ⟨8605, (2 ^ 12080) ||| (2 ^ 14105) ||| (2 ^ 114905) ||| (2 ^ 274160), [4, 5]⟩,
  ⟨8613, decodePositions 9 0x68d88d1a8e99b192ad808e0a0b33813ef81fc302e70, [0, 3, 5, 6]⟩,
  ⟨8619, (2 ^ 434) ||| (2 ^ 11970) ||| (2 ^ 112770) ||| (2 ^ 443954), [3, 6]⟩,
  ⟨8628, (2 ^ 274052) ||| (2 ^ 403114), [2, 7]⟩,
  ⟨8641, decodePositions 8 0xd8b838206627e09b999089fa09e6404788056d, [0, 1, 2, 4, 8, 9]⟩,
  ⟨8657, decodePositions 11 0x161226be26d740fad79f5af352baaa57100fd9816500180a82fd0, [1, 3, 6, 8]⟩,
  ⟨8677, (2 ^ 113085), [5]⟩,
  ⟨8687, decodePositions 8 0x9ca8537ad263c5ca01c0fd7c1e42c3a728519c, [0, 1, 8, 9]⟩,
  ⟨8726, decodePositions 15 0x1bf6df0412c2fa555e6e8959d0cf3a11b841cd26e6944c080926d0fd4c1ef441c9b82fe5, [0, 1, 3, 6, 8, 9]⟩,
  ⟨8731, (2 ^ 48201) ||| (2 ^ 52581) ||| (2 ^ 303031) ||| (2 ^ 317047), [0, 1]⟩,
  ⟨8738, decodePositions 8 0xb72e764816c724d8ca90fd661ea2837a885745, [0, 1, 8, 9]⟩,
  ⟨8800, decodePositions 15 0x1d75c39d9e73014ba76172dcac27856a93a773739dc26f99185302c5f855f503f4984f9b, [1, 2, 4, 5, 7, 8, 9]⟩,
  ⟨8811, decodePositions 8 0xb744b649fec73dd8d07b127d5f2fa9fddd3e47, [0, 1, 8, 9]⟩,
  ⟨8819, (2 ^ 390470), [7]⟩,
  ⟨8832, (2 ^ 395483), [0]⟩,
  ⟨8852, decodePositions 6 0x25171c9df70feb61ccac2a3184f77, [0, 1]⟩,
  ⟨8868, (2 ^ 10313) ||| (2 ^ 12526) ||| (2 ^ 272393) ||| (2 ^ 292553), [4, 5]⟩,
  ⟨8884, (2 ^ 72886) ||| (2 ^ 214006), [3, 7]⟩,
  ⟨8889, decodePositions 8 0xb9be773366e666da5a0afe675acdab58b556e0, [2, 7]⟩,
  ⟨8892, (2 ^ 72910) ||| (2 ^ 214030), [2, 4]⟩,
  ⟨8903, decodePositions 8 0x995773146260d5cc0b20ff841fd383e1d87698, [4, 5]⟩,
  ⟨8929, decodePositions 17 0x6cf9ac10ad4d9869a7cd2dbfa3903471f68b70d08d1a0a5340f0681ded035fa066316669192d1b9d6, [0, 1, 2, 4, 8, 9]⟩,
  ⟨8945, decodePositions 9 0x573ddad67e95d352b8d07e910b3b413da4180682fda, [1, 3, 6]⟩,
  ⟨8958, decodePositions 21 0x70627934af268fe4d1b49913931ab25e1e47a7c8eca91b9d1fb363eb347d648f2a51581a2aabc522f373c44718820d383022, [0, 1, 2, 4, 8, 9]⟩,
  ⟨8973, (2 ^ 371482) ||| (2 ^ 371768) ||| (2 ^ 372790) ||| (2 ^ 375202), [0, 1, 8, 9]⟩,
  ⟨9050, decodePositions 8 0xb734764936c70fd8cfa1d72237c9865048bee4, [0, 1, 8, 9]⟩,
  ⟨9055, decodePositions 8 0xdfc058248a4401430a269a04abe08dd5111d22, [0, 1, 2, 4]⟩,
  ⟨9064, decodePositions 15 0x182466c25dd6b98ad5a35169e8e70d1cd98feb2d11848e90888420fd3013f401870830d9, [1, 2, 3, 4, 6, 8]⟩,
  ⟨9066, decodePositions 8 0x9cbc33795a6436ca11c72526e2255c233b8342, [0, 1, 8, 9]⟩,
  ⟨9080, decodePositions 6 0x3048b258164641e47458186b00acf, [0, 1]⟩,
  ⟨9082, (2 ^ 294742) ||| (2 ^ 329822) ||| (2 ^ 335062) ||| (2 ^ 390302), [2, 7]⟩,
  ⟨9094, (2 ^ 304267) ||| (2 ^ 305167), [0, 1]⟩,
  ⟨9161, (2 ^ 148646) ||| (2 ^ 153371) ||| (2 ^ 274331) ||| (2 ^ 390566), [2, 7]⟩,
  ⟨9187, decodePositions 8 0xb05e15f002aee1d5c0f9cae137a0264204a095, [0, 1, 8, 9]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows10_checked : fifthRows10.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows10_sound : ∀ c, RowSound 5 c (savedLayer fifthRows10 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows10_checked

def fifthRows11 : List RecordedRow := [
  ⟨9217, decodePositions 7 0x18215e2795227ea443bc8216cf1811d9c3, [0, 1]⟩,
  ⟨9224, decodePositions 8 0xe0bb5104695371a689a4b0466ea8c20ad030e3, [0, 1, 2, 4]⟩,
  ⟨9233, decodePositions 8 0xc1037164084bf107ed70b3b613da817ed80a82, [0, 1]⟩,
  ⟨9238, decodePositions 20 0xc2255823cee6e55c303b80316e98e927551cb39d38139cea6f4d4cb9390ed4d31a9a219a602a4afe6473cc1c75030b3, [0, 1, 2, 3, 8, 9]⟩,
  ⟨9243, (2 ^ 310904) ||| (2 ^ 313658) ||| (2 ^ 319064) ||| (2 ^ 322288), [0, 1, 8, 9]⟩,
  ⟨9250, decodePositions 22 0x382cc619e1c30fd861f30b91612d7c254f84a7b08f9e113bc1a6f8212703a5606aebc2df775baee28b5498374224b560208c03051, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨9272, (2 ^ 375286) ||| (2 ^ 379042), [0, 1]⟩,
  ⟨9286, decodePositions 6 0x22c6031dc04af6c8c600183b00a40, [0, 1]⟩,
  ⟨9294, decodePositions 14 0x37a6f6c03dd74bfa987751a458716af7935cd9eb83d4386854cbc709a01c540305e, [0, 1, 3, 6, 8, 9]⟩,
  ⟨9309, (2 ^ 227432) ||| (2 ^ 236264) ||| (2 ^ 366442) ||| (2 ^ 375262), [0, 1]⟩,
  ⟨9336, (2 ^ 201689) ||| (2 ^ 282329), [1]⟩,
  ⟨9349, (2 ^ 10154) ||| (2 ^ 12333) ||| (2 ^ 292394) ||| (2 ^ 395373), [4, 5]⟩,
  ⟨9356, decodePositions 6 0x2df65db9eb10b3a2102c3f9584f19, [0, 1]⟩,
  ⟨9379, (2 ^ 10089) ||| (2 ^ 11097) ||| (2 ^ 212697) ||| (2 ^ 292329), [3, 6]⟩,
  ⟨9389, (2 ^ 31368) ||| (2 ^ 34246) ||| (2 ^ 353635) ||| (2 ^ 356143), [0, 1]⟩,
  ⟨9392, decodePositions 21 0x6029a916950f228e8c91d18d3914471efce2e91c4e237bda6e0b8dc161b4903684a6d060d8a41a4f6341c4683801e6502a5a, [0, 1, 4, 5, 8, 9]⟩,
  ⟨9397, (2 ^ 50435) ||| (2 ^ 58002) ||| (2 ^ 232708) ||| (2 ^ 240458), [8, 9]⟩,
  ⟨9406, decodePositions 10 0x39fbf73b47e6c3dcb9ee8b2e516542de7c59558152e02a54, [0, 3, 6, 7]⟩,
  ⟨9420, (2 ^ 172318) ||| (2 ^ 273118), [9]⟩,
  ⟨9431, (2 ^ 92634) ||| (2 ^ 99000) ||| (2 ^ 353758) ||| (2 ^ 361080), [8, 9]⟩,
  ⟨9443, decodePositions 8 0xb05395e522b2e0565311cab837f146fdd8dc08, [0, 1, 8, 9]⟩,
  ⟨9456, (2 ^ 35) ||| (2 ^ 10812) ||| (2 ^ 111612) ||| (2 ^ 282275), [4, 5]⟩,
  ⟨9484, decodePositions 8 0xb688763dcec76558c6b2e40059dc4b2e193deb, [4, 5]⟩,
  ⟨9489, (2 ^ 76186) ||| (2 ^ 277786) ||| (2 ^ 297946) ||| (2 ^ 459226), [2, 3, 4, 5]⟩,
  ⟨9514, decodePositions 8 0xb81016d7c6d9e5db3b3b071d5e78ab285d64f3, [0, 1, 8, 9]⟩,
  ⟨9519, (2 ^ 394002), [4]⟩,
  ⟨9533, (2 ^ 81543) ||| (2 ^ 92030) ||| (2 ^ 343623) ||| (2 ^ 353758), [0, 1]⟩,
  ⟨9535, decodePositions 7 0x180c8af9ed33e6265e34a838948cd1a55a, [2, 4, 5, 7]⟩,
  ⟨9550, (2 ^ 91443) ||| (2 ^ 92730) ||| (2 ^ 353523) ||| (2 ^ 354826), [0, 1]⟩,
  ⟨9553, (2 ^ 213) ||| (2 ^ 10934) ||| (2 ^ 111734) ||| (2 ^ 393974), [4, 5]⟩,
  ⟨9570, (2 ^ 70763) ||| (2 ^ 212609) ||| (2 ^ 292523) ||| (2 ^ 394049), [3, 6]⟩,
  ⟨9626, decodePositions 8 0x9a157340c6634d4c53b733b2e5a51c66538c8c, [3, 6]⟩,
  ⟨9635, (2 ^ 434629) ||| (2 ^ 437512) ||| (2 ^ 440363) ||| (2 ^ 440373), [0, 8, 9]⟩,
  ⟨9639, decodePositions 8 0xc427d4d3d69577d20e7a2dbb0aa48e95f11712, [0, 1, 2, 4, 8, 9]⟩,
  ⟨9642, decodePositions 7 0xf74cdec7c965492c84045a301526027fb, [0, 1, 3, 4]⟩,
  ⟨9662, decodePositions 6 0x367552802a4a4bc8c5a8158f00a2a, [2, 3, 4, 5]⟩,
  ⟨9667, decodePositions 10 0x2c1d257857acad15734e8bbc51715307c8596a015bc02b15, [2, 4, 5, 7, 8]⟩,
  ⟨9704, (2 ^ 212593) ||| (2 ^ 277835) ||| (2 ^ 394033) ||| (2 ^ 459275), [2, 3, 4, 5]⟩,
  ⟨9718, decodePositions 8 0x9b59732b7e6057ca3072de485a27cb2f8940c7, [4, 5]⟩,
  ⟨9731, (2 ^ 247569) ||| (2 ^ 253008) ||| (2 ^ 346207) ||| (2 ^ 353808), [0, 1]⟩,
  ⟨9738, (2 ^ 31449) ||| (2 ^ 31924) ||| (2 ^ 91459) ||| (2 ^ 92404), [0, 1]⟩,
  ⟨9798, decodePositions 16 0xdbf15a432f4864e90c4d21837cd2ab305d660aacc135981a3ce642b0c67d9841d2815a601b0a, [3, 4, 7]⟩,
  ⟨9813, decodePositions 11 0x11e71980ddaf15e5cd5eb7f2901e6183842cc8845e2815a502b46, [0, 2, 3, 5, 8]⟩,
  ⟨9817, (2 ^ 122511) ||| (2 ^ 122842) ||| (2 ^ 353774) ||| (2 ^ 361310), [8, 9]⟩,
  ⟨9828, (2 ^ 111854) ||| (2 ^ 285035), [4, 5]⟩,
  ⟨9833, decodePositions 7 0x10abb8e92f183a430738598d0b31602b2e, [8, 9]⟩,
  ⟨9843, (2 ^ 232723) ||| (2 ^ 240445) ||| (2 ^ 364625) ||| (2 ^ 364809), [8, 9]⟩,
  ⟨9850, decodePositions 8 0xb06bb5e5f6b316d65ed1232c24564436487b84, [0, 1, 8, 9]⟩,
  ⟨9883, (2 ^ 10151) ||| (2 ^ 11144) ||| (2 ^ 212744) ||| (2 ^ 292391), [3, 6]⟩,
  ⟨9912, (2 ^ 161363) ||| (2 ^ 443603), [3, 5]⟩,
  ⟨9932, decodePositions 9 0x51776a2e3a94ad9292ea03f93064c595f83d3184f13, [0, 2, 4, 5, 7, 8]⟩,
  ⟨9950, decodePositions 8 0xdc0977d02e3525c2b2a67dd4a472cda95117aa, [2, 4, 5, 7]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows11_checked : fifthRows11.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows11_sound : ∀ c, RowSound 5 c (savedLayer fifthRows11 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows11_checked

def fifthRows12 : List RecordedRow := [
  ⟨9961, (2 ^ 129) ||| (2 ^ 11039) ||| (2 ^ 111839) ||| (2 ^ 262209), [4, 5]⟩,
  ⟨9968, decodePositions 12 0xe02f380e2ee33cdc675b8c93692e645bcb8d8b71b0ae326dc28aaa14b, [3, 4, 7]⟩,
  ⟨9977, (2 ^ 111927) ||| (2 ^ 143769) ||| (2 ^ 152247) ||| (2 ^ 264729), [4, 5]⟩,
  ⟨9982, decodePositions 14 0x3776dd165ba0e7306be5f6fcbd61d79812f2785489c9b41b2f1da5992cb21795ce5, [2, 5]⟩,
  ⟨9998, (2 ^ 119222) ||| (2 ^ 461942), [8]⟩,
  ⟨10003, (2 ^ 247043) ||| (2 ^ 253047) ||| (2 ^ 353847) ||| (2 ^ 361142), [8, 9]⟩,
  ⟨10081, decodePositions 6 0x2c556589f87daa4f8ba9d9163b178, [8, 9]⟩,
  ⟨10084, decodePositions 7 0x1bd77366b46099cbc2510c471a26e31c68, [2, 4, 5, 7]⟩,
  ⟨10086, decodePositions 6 0x2e2485bab87e5ccfb041f4e13e238, [8, 9]⟩,
  ⟨10104, decodePositions 7 0xfb579f16f218594177a1ffe018ba0313e, [0, 2, 3, 4, 7, 8]⟩,
  ⟨10124, (2 ^ 177625) ||| (2 ^ 459865), [2, 4]⟩,
  ⟨10176, decodePositions 6 0x2dd5c589984446482f2904dc1d898, [0, 1]⟩,
  ⟨10196, (2 ^ 214730) ||| (2 ^ 295370), [1]⟩,
  ⟨10210, (2 ^ 375510) ||| (2 ^ 378038), [8, 9]⟩,
  ⟨10219, decodePositions 6 0x26c89ccf9b7d9a6f8d6de7bf3cf3e, [8, 9]⟩,
  ⟨10253, decodePositions 12 0xa3c3b3d56618eebf72d7d17af8df5e0aeaa81d31282538c4a25e941ed, [2, 5]⟩,
  ⟨10254, (2 ^ 12100) ||| (2 ^ 12601) ||| (2 ^ 112900) ||| (2 ^ 274681), [2, 7]⟩,
  ⟨10261, decodePositions 12 0xdedfb89a06de01dbbfdb773b668f6407ebb0e57610aec205b5ccac441, [4, 7]⟩,
  ⟨10269, (2 ^ 117195) ||| (2 ^ 153781) ||| (2 ^ 157515) ||| (2 ^ 274741), [2, 7]⟩,
  ⟨10280, decodePositions 8 0xb905d71572ddea5bbc21c0e83813c6aa90d116, [0, 1, 8, 9]⟩,
  ⟨10294, (2 ^ 183460) ||| (2 ^ 194502) ||| (2 ^ 251486) ||| (2 ^ 254738), [0, 1]⟩,
  ⟨10314, (2 ^ 10313) ||| (2 ^ 12624) ||| (2 ^ 111113) ||| (2 ^ 456144), [3, 6]⟩,
  ⟨10327, decodePositions 8 0xb910171602ddb55bb257e8b2fd135f8003ed00, [0, 1, 8, 9]⟩,
  ⟨10341, (2 ^ 274897) ||| (2 ^ 399486), [2, 7]⟩,
  ⟨10372, (2 ^ 365425) ||| (2 ^ 375541), [0, 1]⟩,
  ⟨10377, decodePositions 6 0x24131347624b644962d419f103175, [0, 1]⟩,
  ⟨10393, (2 ^ 10414) ||| (2 ^ 12806) ||| (2 ^ 171694) ||| (2 ^ 274886), [3, 6]⟩,
  ⟨10419, (2 ^ 30358) ||| (2 ^ 32856) ||| (2 ^ 353333) ||| (2 ^ 355901), [0, 1]⟩,
  ⟨10426, (2 ^ 315923) ||| (2 ^ 318534) ||| (2 ^ 375496) ||| (2 ^ 378050), [8, 9]⟩,
  ⟨10430, decodePositions 21 0x626e69013d122fa23c9445e5889850ef661de943a578749d0d2de18f3c31d78626709f46048b400af8014c9d7992caf1d866, [0, 1, 2, 7, 8, 9]⟩,
  ⟨10435, decodePositions 8 0xa3c4947871f1913d8fe5f1f8b386019120321c, [3, 4, 6]⟩,
  ⟨10476, (2 ^ 120704) ||| (2 ^ 181184) ||| (2 ^ 221504) ||| (2 ^ 402944), [2, 3, 4, 7]⟩,
  ⟨10487, decodePositions 8 0x9b6f1349a267b44aade7cc50f8ca1eafebceea, [2, 7]⟩,
  ⟨10496, decodePositions 8 0x68e2e96b5d2cc0a0c184182647a04408508100, [0, 1]⟩,
  ⟨10508, (2 ^ 153985) ||| (2 ^ 157423) ||| (2 ^ 274945) ||| (2 ^ 295105), [2, 7]⟩,
  ⟨10510, (2 ^ 304471) ||| (2 ^ 315607) ||| (2 ^ 372265) ||| (2 ^ 375745), [0, 1]⟩,
  ⟨10516, decodePositions 7 0x1b34ea40674320e638749fae8de070f4fa, [2, 4, 5, 7]⟩,
  ⟨10543, (2 ^ 11998) ||| (2 ^ 12890) ||| (2 ^ 274970), [2]⟩,
  ⟨10572, (2 ^ 10326) ||| (2 ^ 12902), [3]⟩,
  ⟨10575, (2 ^ 275018) ||| (2 ^ 395229), [2, 7]⟩,
  ⟨10637, decodePositions 15 0x182afa2c1fb1d3f4ff7e966f9187f9e23e3c47a788ecf11b91ebe1028820504409e8813c, [4, 7]⟩,
  ⟨10645, decodePositions 11 0x1d85ffa38bf239fe39ff82af28f4251e7c7d95cf8e09a3020813e, [0, 2, 3, 5, 8]⟩,
  ⟨10665, decodePositions 8 0xe9473d1b27a2d9745a4b9165713c6ddf95bbe4, [0, 1, 8, 9]⟩,
  ⟨10687, decodePositions 8 0xbaf9d72d9ae4405c5807e000fb401f4d6be29a, [2, 7]⟩,
  ⟨10696, (2 ^ 73178) ||| (2 ^ 120846) ||| (2 ^ 181326) ||| (2 ^ 294938), [2, 3, 4, 7]⟩,
  ⟨10707, decodePositions 13 0x61e69c2e5f858e70a2fe1369c1a438268ef940d1f08a3c22969212ca891f48, [0, 1, 2, 3, 8, 9]⟩,
  ⟨10714, (2 ^ 234824) ||| (2 ^ 235905) ||| (2 ^ 238769) ||| (2 ^ 238952), [0, 1, 8, 9]⟩,
  ⟨10718, decodePositions 8 0xd7bbdaf74359f66aa161281220190402287688, [3, 6]⟩,
  ⟨10723, decodePositions 6 0x289e43f63e7d8b4f8aa9ec6333b48, [4, 6, 8, 9]⟩,
  ⟨10764, decodePositions 10 0x3620d6b1b7d4fefa18e9f67bbe3374b178961e818be0313a, [2, 4, 5, 7, 8]⟩,
  ⟨10775, decodePositions 6 0x379fc2a5784b16c95ae018bb02f78, [2, 3, 4, 7]⟩,
  ⟨10805, (2 ^ 364082) ||| (2 ^ 365346), [8, 9]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows12_checked : fifthRows12.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows12_sound : ∀ c, RowSound 5 c (savedLayer fifthRows12 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows12_checked

def fifthRows13 : List RecordedRow := [
  ⟨10808, decodePositions 6 0x1fa9bbed7e7cec6f8e89d33bb98a3, [8, 9]⟩,
  ⟨10826, (2 ^ 295200) ||| (2 ^ 336399) ||| (2 ^ 396879), [2, 7]⟩,
  ⟨10845, (2 ^ 143743) ||| (2 ^ 154959) ||| (2 ^ 204223) ||| (2 ^ 296079), [3, 6]⟩,
  ⟨10862, decodePositions 12 0xc492f0d6b1d753bae9675cb6e98dd612b9222c1a74a34de069b68cb35, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨10867, decodePositions 8 0x9a659346e263eb4aa7975d2ee1addc27f380f3, [3, 6]⟩,
  ⟨10875, (2 ^ 81506) ||| (2 ^ 94457) ||| (2 ^ 186827) ||| (2 ^ 198823), [8, 9]⟩,
  ⟨10882, decodePositions 14 0x3a4bf74936e925bd2307071cd2fe7a43f3211e5abb3b09376116ec22ad843593027, [0, 1, 3, 6, 8, 9]⟩,
  ⟨10897, (2 ^ 119) ||| (2 ^ 13853) ||| (2 ^ 201719) ||| (2 ^ 296093), [3, 6]⟩,
  ⟨10920, (2 ^ 195) ||| (2 ^ 13683), [3]⟩,
  ⟨10931, (2 ^ 77955) ||| (2 ^ 219075) ||| (2 ^ 296211) ||| (2 ^ 397011), [2, 4]⟩,
  ⟨10935, decodePositions 14 0x37da1ec273d8481ab20f5208624f3b0ee15fc0eb8c05715390a870da0d61599d673, [0, 1, 2, 4, 6, 8, 9]⟩,
  ⟨10940, (2 ^ 143835) ||| (2 ^ 154863), [3]⟩,
  ⟨11020, (2 ^ 202913) ||| (2 ^ 457240), [4, 5]⟩,
  ⟨11043, (2 ^ 245145) ||| (2 ^ 259446) ||| (2 ^ 472105) ||| (2 ^ 477376), [8, 9]⟩,
  ⟨11050, decodePositions 14 0x30e5b53076a430124bd9fadabf59a7eaf2fd399a480170f82e1785c224b83e921c0, [0, 1, 3, 6, 8, 9]⟩,
  ⟨11094, decodePositions 8 0xc1be16202ebfb3570fbad0a4d23c507169e2e9, [0, 1, 3, 6, 8]⟩,
  ⟨11109, decodePositions 6 0x21a9a28069108e0210c42c9604f51, [0, 1, 2, 4]⟩,
  ⟨11125, (2 ^ 254729) ||| (2 ^ 255915) ||| (2 ^ 436381) ||| (2 ^ 437355), [0, 1]⟩,
  ⟨11134, (2 ^ 182593) ||| (2 ^ 195336) ||| (2 ^ 351425) ||| (2 ^ 356616), [0, 1]⟩,
  ⟨11157, decodePositions 5 0x60db4a42e947e192e5a25ac6, [2, 7]⟩,
  ⟨11181, (2 ^ 74415) ||| (2 ^ 143886) ||| (2 ^ 155055) ||| (2 ^ 385806), [3, 6]⟩,
  ⟨11217, (2 ^ 114543) ||| (2 ^ 335846) ||| (2 ^ 336303) ||| (2 ^ 396783), [2, 7]⟩,
  ⟨11233, (2 ^ 1415) ||| (2 ^ 13961) ||| (2 ^ 162695) ||| (2 ^ 203015), [4, 5]⟩,
  ⟨11270, (2 ^ 402625), [6]⟩,
  ⟨11275, decodePositions 12 0x7ea8af9039e00934a125f6a2be401798cac9fc4bba897748916a03692, [0, 1, 2, 4, 5, 7, 8]⟩,
  ⟨11281, (2 ^ 309) ||| (2 ^ 13997) ||| (2 ^ 74477) ||| (2 ^ 383349), [3, 6]⟩,
  ⟨11282, (2 ^ 1200) ||| (2 ^ 13985) ||| (2 ^ 74465) ||| (2 ^ 202800), [4, 5]⟩,
  ⟨11307, (2 ^ 14018) ||| (2 ^ 155138) ||| (2 ^ 336578), [1, 2]⟩,
  ⟨11314, decodePositions 16 0xe11237366ae6ca5c048b80894c0469162c368574ca4e9941cc81b99024bc0a702142208836c5, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨11414, decodePositions 12 0xbad4b75a2aeb33dce359a60d34bf26960cca969087b0d5f5b0332c2e6, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨11419, decodePositions 8 0xbaccd668bacc40597511a67a33c9c62a40bb9a, [3, 6]⟩,
  ⟨11453, decodePositions 6 0x30710521e09e105211801af000482, [2, 3, 4, 5]⟩,
  ⟨11456, (2 ^ 73502) ||| (2 ^ 214622), [3, 7]⟩,
  ⟨11461, decodePositions 8 0xd7c11af7c3552e682e475766eaa21d538366c2, [4, 5]⟩,
  ⟨11470, decodePositions 8 0xb7fdf6fbf2cbd4d9644ae6d75c4beb81e56d9e, [2, 7]⟩,
  ⟨11473, decodePositions 6 0x21ab8a769241c5c837d4f1751d915, [0, 1, 2, 4]⟩,
  ⟨11489, decodePositions 9 0x6c2d6d7537aaf1b51c260db56925c210c827a9035ae, [0, 1, 3, 6, 8]⟩,
  ⟨11536, decodePositions 40 0xebd9dd75c3a6c674c32d8299affc358066a670b0c9d5f2caba87573b29af1d35e326bb74d7689ae9535c526b194d4ba99e39337c258154a65476134eb779d6e73adcc75b80eb449d66e3ac7075058e90c9b95d368e462098c1ac97f872f570, [0, 1, 2, 4, 5, 7, 8, 9]⟩,
  ⟨11577, decodePositions 8 0xe9829d13f79690716887487cdf081b976b6588, [0, 1, 8, 9]⟩,
  ⟨11604, (2 ^ 205806) ||| (2 ^ 274814) ||| (2 ^ 387246) ||| (2 ^ 456254), [2, 3, 4, 7]⟩,
  ⟨11615, decodePositions 8 0x9ac4934522677f4b5e860c68be3216eb42d52e, [2, 7]⟩,
  ⟨11649, (2 ^ 236308) ||| (2 ^ 238667), [8, 9]⟩,
  ⟨11663, (2 ^ 317099) ||| (2 ^ 319156), [8, 9]⟩,
  ⟨11689, decodePositions 20 0xdf88d8401a91e34f2ef6beaed7d39af9fb5e2b6bbc2d54fda3e1b281f63654c69998b9fb14cf6298cc517d8a18a7cef, [0, 1, 4, 5, 8, 9]⟩,
  ⟨11705, decodePositions 22 0x2710b4d84e9b063360b66c0c4d7469ae0935a366a834d34499f8133926583b4a6f8760feebe2dd713bae1575c26eb47dc7e93729f, [0, 1, 2, 3, 6, 8, 9]⟩,
  ⟨11718, decodePositions 21 0x52da7a4ab921f721c8e35527583aeb024d602aab7bf56f72adb3d5b252b54e5643eabbd55723aae4155466a45cd4547a7caf, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨11733, (2 ^ 472232) ||| (2 ^ 472964) ||| (2 ^ 477944) ||| (2 ^ 478364), [0, 1, 8]⟩,
  ⟨11783, decodePositions 8 0x9acdd3514669044b0fc60c68be6216c3e2caa9, [0, 1, 8, 9]⟩,
  ⟨11785, decodePositions 20 0xded4f4789e7e6348a929122f2243a4473c886390f3f2027a3f80c69078c6ff14a7e27e0c4f8f89edf13d9943630fd06, [0, 1, 2, 7, 8, 9]⟩,
  ⟨11801, decodePositions 23 0x1387ae6beacd7d39af6f35d5e6aafcd3729619eec399d7ab3adb275b62eb6c1d6d6bad9e75b00eb3f1d604ba8107479ae4011b983368c8, [1, 3, 4, 6, 8, 9]⟩,
  ⟨11834, decodePositions 12 0xdf58339f166b28cd37e9a59b21305a09c1b7781bdce33a18659a8cad8, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨11850, decodePositions 8 0x7ce82f8be9ea58bcf1a5f1b0bc9e16d4cad4c9, [3, 6]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows13_checked : fifthRows13.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows13_sound : ∀ c, RowSound 5 c (savedLayer fifthRows13 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows13_checked

def fifthRows14 : List RecordedRow := [
  ⟨11876, decodePositions 8 0xe9881d121396aa716599ac813432667424a8b9, [0, 1, 8, 9]⟩,
  ⟨11906, decodePositions 8 0xe9935d1613967b716ec7e54cf9259e0aa3bd4c, [0, 1, 8, 9]⟩,
  ⟨11911, decodePositions 8 0xdf63348a668d2cc3659548b26e0641b4c82e59, [3, 6]⟩,
  ⟨11920, decodePositions 22 0x270c0cd7ed9afcf35f966bf24d7d89ade935ae267ba4ce1b94d58ebb05d6b6bad6775acaeb591d6a03acec75876e9f11d1cc3687c, [0, 1, 2, 4, 8, 9]⟩,
  ⟨11922, decodePositions 8 0x60bacbe7896cbe2cb3c2e6d45cb90af2915c34, [0, 1, 8, 9]⟩,
  ⟨11952, (2 ^ 74804) ||| (2 ^ 276404) ||| (2 ^ 296564) ||| (2 ^ 457844), [2, 3, 4, 5]⟩,
  ⟨11972, decodePositions 8 0x71fb8e1699c22cb68585f1ccbc97170242cad8, [4, 5]⟩,
  ⟨12068, decodePositions 8 0x74700e1ac5c1e6b685860c00be5716c7aacad8, [0, 1, 8, 9]⟩,
  ⟨12098, decodePositions 12 0xdf94377b26ccf0d933db20196401e75c2cd5609aabd33f064350a7c89, [2, 5]⟩,
  ⟨12103, decodePositions 8 0xc33354b56a92bd487fa6a9b4496e820ad0397a, [2, 4, 8, 9]⟩,
  ⟨12112, decodePositions 16 0xe9975d281ba20f74162df691819a242a44368868350c3af9830d2fb825e5cca90a0dbf412308, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨12114, decodePositions 12 0xdee02dd755b9503729e6d192c8f85433091ec11c6aa3568468020cfff, [4, 7]⟩,
  ⟨12124, (2 ^ 74562) ||| (2 ^ 102314) ||| (2 ^ 162794) ||| (2 ^ 296322), [2, 3, 4, 5]⟩,
  ⟨12129, decodePositions 8 0xe9829d290b9f0072c90747e8e3401bdc83682a, [4, 5]⟩,
  ⟨12144, (2 ^ 104864) ||| (2 ^ 165344) ||| (2 ^ 205664) ||| (2 ^ 387104), [2, 3, 4, 7]⟩,
  ⟨12164, decodePositions 8 0xea2f1d26b3a24272d4a9a7593407a67424c6d9, [2, 7]⟩,
  ⟨12170, decodePositions 8 0xe95b3d23339686720792dbda5a164a09913d2a, [3, 6]⟩,
  ⟨12186, decodePositions 11 0x174b6ae0eddbfc0b7e1321031d1a4b928571ff2e3e59a06caa359, [0, 1, 2, 4, 6, 8, 9]⟩,
  ⟨12222, decodePositions 21 0x70549e0a6fc14c7813feff17dfc67bf67f7eccefd7bded2fbd22779c56f2eedbd8fb319f642fd2d18a48d721badaa4c1cad8, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨12237, (2 ^ 184544) ||| (2 ^ 185672) ||| (2 ^ 194504) ||| (2 ^ 198104), [0, 1, 9]⟩,
  ⟨12276, (2 ^ 219314) ||| (2 ^ 276246) ||| (2 ^ 400754) ||| (2 ^ 457686), [2, 3, 4, 5]⟩,
  ⟨12287, decodePositions 8 0x9a92d347e264004a088613e4bbe017495ac808, [4, 5]⟩,
  ⟨12296, (2 ^ 73564) ||| (2 ^ 215791) ||| (2 ^ 295324) ||| (2 ^ 397231), [3, 6]⟩,
  ⟨12308, decodePositions 6 0x291b7d1acf90bdea933d2f57a560f, [4, 5]⟩,
  ⟨12316, (2 ^ 65264) ||| (2 ^ 114980) ||| (2 ^ 166064) ||| (2 ^ 296420), [2, 4]⟩,
  ⟨12329, (2 ^ 194760) ||| (2 ^ 196343) ||| (2 ^ 436680) ||| (2 ^ 438296), [0, 1]⟩,
  ⟨12333, (2 ^ 182280) ||| (2 ^ 195640) ||| (2 ^ 424200) ||| (2 ^ 436844), [0, 1]⟩,
  ⟨12343, (2 ^ 177598) ||| (2 ^ 296456), [4, 5]⟩,
  ⟨12353, decodePositions 8 0xd7d11af70b54e46a11f9a98b352ba68a44c89f, [0, 1, 8, 9]⟩,
  ⟨12365, decodePositions 12 0xec3c7d2d8fa2b1f19cbdf88748f0e7f98b0a915b0aab5615670c9c183, [4, 7]⟩,
  ⟨12366, (2 ^ 14047) ||| (2 ^ 16420) ||| (2 ^ 177700) ||| (2 ^ 457567), [4, 5]⟩,
  ⟨12373, decodePositions 12 0xc3c233558e6aaecd5039485721a8e1bf19cf911c76a38d5471a88b0b1, [2, 5]⟩,
  ⟨12381, (2 ^ 153195) ||| (2 ^ 155227) ||| (2 ^ 173355) ||| (2 ^ 457627), [4, 5]⟩,
  ⟨12459, (2 ^ 426280) ||| (2 ^ 435384) ||| (2 ^ 475704) ||| (2 ^ 477750), [8, 9]⟩,
  ⟨12466, decodePositions 6 0x29780d22f688582ae4042180836f6, [8, 9]⟩,
  ⟨12500, (2 ^ 153246) ||| (2 ^ 155359) ||| (2 ^ 173406) ||| (2 ^ 395166), [4, 5]⟩,
  ⟨12507, (2 ^ 73779) ||| (2 ^ 154419) ||| (2 ^ 155227) ||| (2 ^ 397147), [3, 6]⟩,
  ⟨12541, decodePositions 8 0xd7ca7af7c35502ea06075f9eeab4dd5383a5b3, [0, 1, 8, 9]⟩,
  ⟨12559, decodePositions 5 0x6fc2ca5ecf48eb0e0b604367, [8, 9]⟩,
  ⟨12568, (2 ^ 186519) ||| (2 ^ 198695) ||| (2 ^ 428439) ||| (2 ^ 439832), [8, 9]⟩,
  ⟨12580, (2 ^ 132176) ||| (2 ^ 135039) ||| (2 ^ 434277) ||| (2 ^ 436785), [0, 1]⟩,
  ⟨12585, (2 ^ 53297) ||| (2 ^ 55853) ||| (2 ^ 235878) ||| (2 ^ 238799), [8, 9]⟩,
  ⟨12588, decodePositions 21 0x6fc44c3cef2191160ebac1ce57e0eaf0b95e14abb0b5643eaabb95521aa81154ed4a78354f0027cef4ee9e9dd1936bba5f04, [0, 1, 4, 5, 8, 9]⟩,
  ⟨12599, decodePositions 9 0x523c2a477cfd071f45e3dd345ef9eb5fbc1be1037be, [2, 3, 6, 8]⟩,
  ⟨12604, decodePositions 6 0x2f5bf4856a825fcd29a9449f0ff7e, [2, 4, 5, 7]⟩,
  ⟨12624, decodePositions 10 0x2918d522d861558be71579dcacb6441b0a81de41b8d036d8, [0, 2, 4, 5, 7]⟩,
  ⟨12644, (2 ^ 114846), [4]⟩,
  ⟨12660, decodePositions 8 0xd7cc3af8875568ea0f144cb086c450845a104b, [0, 1, 8, 9]⟩,
  ⟨12671, (2 ^ 49205) ||| (2 ^ 50225) ||| (2 ^ 316555) ||| (2 ^ 319393), [8, 9]⟩,
  ⟨12716, (2 ^ 73733) ||| (2 ^ 154373) ||| (2 ^ 155166) ||| (2 ^ 397086), [3, 6]⟩,
  ⟨12727, (2 ^ 14360) ||| (2 ^ 16509) ||| (2 ^ 177789) ||| (2 ^ 399549), [4, 5]⟩,
  ⟨12728, decodePositions 8 0xdf9194ba4292063f3967e724fa429f4832b890, [8, 9]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows14_checked : fifthRows14.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows14_sound : ∀ c, RowSound 5 c (savedLayer fifthRows14 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows14_checked

def fifthRows15 : List RecordedRow := [
  ⟨12742, (2 ^ 34508) ||| (2 ^ 37200) ||| (2 ^ 432100) ||| (2 ^ 433168), [8, 9]⟩,
  ⟨12772, decodePositions 13 0x68957d12aba254344a6d72e3ae5c55cb86b96f486a46974897d911d6b0ffd6, [2, 5]⟩,
  ⟨12777, decodePositions 8 0xc20c4d2e7985482fa2e5b0acb2d20beda1731c, [0, 4, 7, 8]⟩,
  ⟨12795, (2 ^ 426909) ||| (2 ^ 437019) ||| (2 ^ 469387) ||| (2 ^ 477339), [0, 1]⟩,
  ⟨12806, (2 ^ 134942) ||| (2 ^ 135187) ||| (2 ^ 194793) ||| (2 ^ 195422), [0, 1]⟩,
  ⟨12852, (2 ^ 74600) ||| (2 ^ 276200) ||| (2 ^ 296360) ||| (2 ^ 457640), [2, 3, 4, 5]⟩,
  ⟨12863, decodePositions 8 0xb9dc16ded6dacb5b42261440bcbd5736cac942, [4, 5]⟩,
  ⟨12866, decodePositions 8 0xe95bdd14fe91cfd1eed90c3ed19b57c6caf7aa, [0, 1, 2, 3, 6]⟩,
  ⟨12875, decodePositions 18 0x37de567007cdff3997a732f066220cb7ef96f872c39e51e1ca3a18ba1316ebc85ca6abc4ae18821310374a, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨12879, (2 ^ 356861) ||| (2 ^ 356874) ||| (2 ^ 359714) ||| (2 ^ 362599), [1, 8, 9]⟩,
  ⟨12882, decodePositions 8 0xb823f70196da9bdb3ce1a0da33c2462b90c539, [3, 6]⟩,
  ⟨12919, decodePositions 5 0x436dc4bcb870370202c0371c, [2, 3, 4, 5]⟩,
  ⟨12928, decodePositions 12 0xd7689ae49f569c67bfca462d48b818522305185f2d8b2bf12f2b25e20, [0, 2, 4, 5, 7, 8]⟩,
  ⟨12960, decodePositions 6 0x2c6dc589f8422ac7ed38ee5c1d8f8, [0, 1]⟩,
  ⟨12980, (2 ^ 216150) ||| (2 ^ 296790), [1]⟩,
  ⟨12987, (2 ^ 397506) ||| (2 ^ 456834), [4, 5]⟩,
  ⟨13039, (2 ^ 165934) ||| (2 ^ 296780), [2, 7]⟩,
  ⟨13053, decodePositions 8 0xd7fc9ad15f4cfb679089b7af3582e68e74a088, [0, 1, 8, 9]⟩,
  ⟨13079, decodePositions 14 0x35bd96ae00cecd172dca73b84df327e5e4f94e1dc52306b25f1f0b319108601d928, [0, 2, 4, 5, 7, 8, 9]⟩,
  ⟨13109, decodePositions 20 0xc225d823b2eb045d37cb95b96df6a927751cac9c30735afa69e84ce1e90edcd31b9a2162602e4afd8473b01c77030ac, [0, 1, 4, 6, 8, 9]⟩,
  ⟨13110, decodePositions 8 0xbc5e921b192fc3231f44326884408f1b31d95c, [0, 1]⟩,
  ⟨13117, decodePositions 8 0xdfbfd0e4f95ffe2713c4c17c74ef024fe0397e, [0, 1, 2, 4]⟩,
  ⟨13125, decodePositions 8 0xbb23921c0847d8087060b2e813f381c41000dc, [0, 1]⟩,
  ⟨13155, decodePositions 8 0xd7f47ae4cf4ba6e7bf0ba6c76456ac7d858d21, [0, 1, 8, 9]⟩,
  ⟨13182, (2 ^ 4553) ||| (2 ^ 14419) ||| (2 ^ 296659) ||| (2 ^ 457939), [2, 7]⟩,
  ⟨13236, decodePositions 21 0x498d191d7d23af246b148917911cf2237a4419c86eb906ef1fb463ec547cee8af5f14eba292fc38bb57f2c9c359301d935d6, [0, 1, 2, 4, 8, 9]⟩,
  ⟨13247, (2 ^ 371338) ||| (2 ^ 372190) ||| (2 ^ 372368) ||| (2 ^ 381718), [0, 1, 8, 9]⟩,
  ⟨13248, decodePositions 6 0x26b234c87e4230c8106501df1d8c9, [0, 1]⟩,
  ⟨13256, (2 ^ 295386) ||| (2 ^ 335706) ||| (2 ^ 337158) ||| (2 ^ 397638), [4, 5]⟩,
  ⟨13268, (2 ^ 383113), [0]⟩,
  ⟨13276, decodePositions 14 0x37a636bf29d736fa9817518c58812af9135cf4eb87f438d454c8c981512bc31c2d4, [0, 1, 3, 6, 8, 9]⟩,
  ⟨13281, (2 ^ 46042) ||| (2 ^ 52678) ||| (2 ^ 305912) ||| (2 ^ 317012), [0, 1]⟩,
  ⟨13303, decodePositions 6 0x2f1472606c4631c3da381c9600a4e, [0, 1]⟩,
  ⟨13312, (2 ^ 317036) ||| (2 ^ 321032), [0, 1]⟩,
  ⟨13323, (2 ^ 229591) ||| (2 ^ 236191) ||| (2 ^ 363561) ||| (2 ^ 375429), [0, 1]⟩,
  ⟨13330, decodePositions 15 0x1bf37e436fc30c555cbe97e7d2c22a24a7432ae8438107049bac5130b024dd43fe307c79, [0, 1, 3, 6, 8, 9]⟩,
  ⟨13366, decodePositions 8 0x9b6f13564a68aa4a059421a483250fea39f903, [0, 1, 8, 9]⟩,
  ⟨13374, decodePositions 11 0x1afe275ba6eaf11d5e13a9b452fe1a5f83421fe78ccc1c4183843, [0, 3, 6, 8]⟩,
  ⟨13389, decodePositions 8 0xbb29f21b1e1c03a770f4cc5e9709d216ba419f, [0, 1, 2, 4, 8, 9]⟩,
  ⟨13416, decodePositions 8 0xba6656429ec7f2d8c6b421f083e00efd39db6b, [0, 1, 8, 9]⟩,
  ⟨13437, (2 ^ 154136) ||| (2 ^ 155527) ||| (2 ^ 397447), [5]⟩,
  ⟨13444, (2 ^ 365109) ||| (2 ^ 365709), [0, 1]⟩,
  ⟨13446, (2 ^ 4566) ||| (2 ^ 14708) ||| (2 ^ 296948) ||| (2 ^ 387606), [2, 7]⟩,
  ⟨13449, decodePositions 6 0x2440634d0c4c1988c9341cc600b0d, [0, 1]⟩,
  ⟨13490, decodePositions 8 0xba62f6435ec7cad8d8a1c022359e86ac48beb4, [0, 1, 8, 9]⟩,
  ⟨13495, decodePositions 15 0x1afeef5b8c6af3bd5c7ba036708dfd257fa4afb21ffda67ea10ca3b384496f41cbf8397d, [0, 2, 3, 4, 6, 8]⟩,
  ⟨13504, decodePositions 8 0xdeac18248244004394069a00a9b80e1a011d20, [0, 1, 2, 4]⟩,
  ⟨13506, decodePositions 8 0x9b77b3576a6948ca0ec7592ee1c7dc2eeb83d2, [0, 1, 8, 9]⟩,
  ⟨13565, (2 ^ 310952) ||| (2 ^ 316552) ||| (2 ^ 316892) ||| (2 ^ 319394), [0, 1, 8, 9]⟩,
  ⟨13573, decodePositions 21 0x62417c47ff88fdb1169e2175c428f8679f0c456178ec226b81c9b039260312bbf8d77c5eede0c385c69838b015538caa5fdc, [0, 1, 2, 4, 8, 9]⟩,
  ⟨13643, decodePositions 17 0x67161cd17f988bf300fe6019cb0c78fa3f1f44e3e5fc7c638bb0f16cbde32890e090e111407403884, [0, 1, 2, 4, 8, 9]⟩,
  ⟨13647, decodePositions 9 0x6aee1d4c7297f052fc4210c53c6d0765741c4083848, [0, 3, 6]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows15_checked : fifthRows15.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows15_sound : ∀ c, RowSound 5 c (savedLayer fifthRows15 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows15_checked


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
