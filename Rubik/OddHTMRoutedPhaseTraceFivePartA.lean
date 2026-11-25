module

public import Rubik.OddHTMRoutedPhaseTraceFour
public import Rubik.OddHTMRoutedPhaseSparse

/-! Check a batch of saved corner rows at radius 5. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def fifthRows0 : List RecordedRow := [
  ⟨0, (2 ^ 0), []⟩,
  ⟨11, (2 ^ 288) ||| (2 ^ 17280), [3]⟩,
  ⟨15, (2 ^ 336) ||| (2 ^ 19440), [3]⟩,
  ⟨20, decodePositions 30 0x34a5d694b8d2967566eaacdc559b3762008c46113be1f77a3eef0762009d800904811d48220203f1206ef40ddd01ba50372c065400c4e6189c02c6a051930a32013b0c04ec0003c, [1, 2, 3, 4, 5, 7, 8]⟩,
  ⟨28, decodePositions 6 0xbd35174d6118fa226e404fe00026, [0, 2, 4, 5, 8]⟩,
  ⟨33, (2 ^ 459325), [3]⟩,
  ⟨70, (2 ^ 25) ||| (2 ^ 9396) ||| (2 ^ 210996) ||| (2 ^ 262105), [2, 7]⟩,
  ⟨106, (2 ^ 50) ||| (2 ^ 15876) ||| (2 ^ 383090) ||| (2 ^ 459396), [2, 7]⟩,
  ⟨108, decodePositions 6 0x713409db012c3424ea0441104ef0, [0, 1]⟩,
  ⟨119, (2 ^ 216290) ||| (2 ^ 296930), [1]⟩,
  ⟨124, decodePositions 6 0x2c4d258998288a4501289d9213b18, [8, 9]⟩,
  ⟨132, decodePositions 6 0x1fb7d3d942763e0ec6d04f3809e34, [8, 9]⟩,
  ⟨150, decodePositions 8 0xe0a6376466479898a99076520c57403de80691, [0, 1, 2, 4, 8, 9]⟩,
  ⟨165, decodePositions 10 0x2ad77d5a8fab51b5697518f8a281810e78165c00558800d8, [1, 3, 6]⟩,
  ⟨182, (2 ^ 181) ||| (2 ^ 19657) ||| (2 ^ 221257), [3]⟩,
  ⟨202, (2 ^ 206) ||| (2 ^ 77977) ||| (2 ^ 383246), [3, 6]⟩,
  ⟨215, (2 ^ 204) ||| (2 ^ 9638) ||| (2 ^ 262284), [2, 7]⟩,
  ⟨217, (2 ^ 258) ||| (2 ^ 19082) ||| (2 ^ 262310) ||| (2 ^ 443750), [0, 7, 8]⟩,
  ⟨224, (2 ^ 277) ||| (2 ^ 15710) ||| (2 ^ 101077) ||| (2 ^ 277790), [4, 5]⟩,
  ⟨233, decodePositions 10 0x3609bec130d6b51a94bd18ff228841330816770055f00144, [3, 4, 6, 8]⟩,
  ⟨238, (2 ^ 37) ||| (2 ^ 7070) ||| (2 ^ 168350) ||| (2 ^ 443557), [4, 5]⟩,
  ⟨248, (2 ^ 15720) ||| (2 ^ 100981) ||| (2 ^ 297960), [4, 5]⟩,
  ⟨274, (2 ^ 25) ||| (2 ^ 17545) ||| (2 ^ 201625) ||| (2 ^ 299785), [3, 6]⟩,
  ⟨288, decodePositions 21 0x68c49d188fa3116a8a4d5147aa28b42cd68599d0b31a058b40b0e8160d015d9f1db2cf25d880b78c927602276040ec480169, [0, 1, 2, 3, 4, 6, 8]⟩,
  ⟨299, decodePositions 10 0x3679ed7b0daeaab5d54ebaa8c0105463fa8a2144452859dd, [0, 4, 7, 8]⟩,
  ⟨303, decodePositions 9 0x58695b0d2761a46b4e6a811d3154a4f1144cc28597d, [0, 2, 3, 5, 8]⟩,
  ⟨308, (2 ^ 34776) ||| (2 ^ 36984) ||| (2 ^ 357336) ||| (2 ^ 359544), [1]⟩,
  ⟨321, (2 ^ 349) ||| (2 ^ 16118) ||| (2 ^ 298358) ||| (2 ^ 459638), [2, 7]⟩,
  ⟨343, (2 ^ 60589) ||| (2 ^ 383149), [0]⟩,
  ⟨352, decodePositions 6 0x272e94df121383225d48484904f2d, [0, 1]⟩,
  ⟨372, decodePositions 7 0xff209f01313bf0134d21d0d40564000f2, [0, 2, 3, 4, 7, 8]⟩,
  ⟨383, (2 ^ 170869) ||| (2 ^ 453109), [3, 7]⟩,
  ⟨414, decodePositions 8 0x80192d2f0557208ed49076520c57403de80691, [0, 1, 2, 4, 8, 9]⟩,
  ⟨429, decodePositions 11 0x156bb6ad5fd5abdab5235697d1910a284811f5816680057080108, [1, 3, 6, 8]⟩,
  ⟨439, (2 ^ 101078) ||| (2 ^ 262358), [3, 5]⟩,
  ⟨448, decodePositions 11 0x13dbba768a2ff895fdd0bfa51705e9d996113121aaf4057700114, [0, 2, 4, 5, 7]⟩,
  ⟨467, decodePositions 9 0x68d94d1acda342f466b4597a450c23b5844d76859b9, [0, 1, 3, 6, 8]⟩,
  ⟨471, decodePositions 6 0x200712c22d135dc26ac42cdd04fe1, [0, 1, 2, 4]⟩,
  ⟨484, decodePositions 6 0x2c8f858aac121841d6482b9804fec, [0, 1]⟩,
  ⟨489, (2 ^ 218498) ||| (2 ^ 299138), [1]⟩,
  ⟨494, (2 ^ 302) ||| (2 ^ 7080) ||| (2 ^ 60782) ||| (2 ^ 168360), [4, 5]⟩,
  ⟨515, decodePositions 6 0x3841e98b12124fc249042cf505011, [0, 1, 2, 4]⟩,
  ⟨519, decodePositions 8 0xd1b2da3593468368cdbbb322c7aa8493e859e9, [0, 1, 3, 6, 8]⟩,
  ⟨535, (2 ^ 60829) ||| (2 ^ 383389), [0]⟩,
  ⟨544, decodePositions 6 0x1cde937f6a110a41afa830848501d, [0, 1]⟩,
  ⟨553, (2 ^ 162) ||| (2 ^ 14762) ||| (2 ^ 101126) ||| (2 ^ 161606), [0, 5, 8]⟩,
  ⟨560, (2 ^ 241) ||| (2 ^ 16166) ||| (2 ^ 161521) ||| (2 ^ 459686), [2, 7]⟩,
  ⟨569, decodePositions 11 0x1ad6bf585beb0b2d6161a94a1192f2282411148165f0058f000e4, [2, 3, 6, 8]⟩,
  ⟨574, (2 ^ 97) ||| (2 ^ 9686) ||| (2 ^ 110486) ||| (2 ^ 262177), [2, 7]⟩,
  ⟨631, (2 ^ 100898) ||| (2 ^ 262178), [3, 7]⟩,
  ⟨640, decodePositions 10 0x3af8cf5ec0ebbb9d48167b1d4ec601353223614051d00060, [0, 2, 4, 5, 7]⟩,
  ⟨671, (2 ^ 109) ||| (2 ^ 6938) ||| (2 ^ 168218) ||| (2 ^ 208538), [4, 5]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows0_checked : fifthRows0.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows0_sound : ∀ c, RowSound 5 c (savedLayer fifthRows0 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows0_checked

def fifthRows1 : List RecordedRow := [
  ⟨672, decodePositions 18 0x3231be4632c8c618f71f1ee1630e3c61b93b0f9d8a23b13c3c52c762089da213b3c0b1ac13b0804ed00042, [0, 6, 8]⟩,
  ⟨683, decodePositions 8 0xbb29523db934172284a11ee421cf82cd104f9a, [0, 1]⟩,
  ⟨687, decodePositions 8 0x697fc97ef9140d0ed1a11f5c21c082cb904fca, [0, 1]⟩,
  ⟨692, (2 ^ 26148) ||| (2 ^ 26244) ||| (2 ^ 429348) ||| (2 ^ 429444), [2, 4, 5, 7]⟩,
  ⟨705, (2 ^ 84) ||| (2 ^ 15578) ||| (2 ^ 100884), [4, 5]⟩,
  ⟨710, (2 ^ 86) ||| (2 ^ 19705) ||| (2 ^ 60566) ||| (2 ^ 402745), [3, 6]⟩,
  ⟨722, decodePositions 19 0x1ca25f9013ced6e9dad52eb2dd93837fcb5b42e9134d2267a44cd489988f27d1e4c2342f468504f1c000b880169, [0, 3, 6, 8, 9]⟩,
  ⟨747, (2 ^ 60876) ||| (2 ^ 214899) ||| (2 ^ 322956) ||| (2 ^ 335859), [4, 5]⟩,
  ⟨749, (2 ^ 101196) ||| (2 ^ 322956) ||| (2 ^ 334731) ||| (2 ^ 455691), [3, 6]⟩,
  ⟨845, decodePositions 6 0x25339ca29b288665016c9e4d13c7a, [8, 9]⟩,
  ⟨848, (2 ^ 40866) ||| (2 ^ 40922), [8, 9]⟩,
  ⟨878, (2 ^ 40897) ||| (2 ^ 57061) ||| (2 ^ 310133) ||| (2 ^ 321173), [0, 1]⟩,
  ⟨883, decodePositions 16 0xdc56b76a060100b31b55286a7dd0cfb969f6b83ed426300428bc851300a214143bc0f1a80241, [0, 1, 3, 6, 8, 9]⟩,
  ⟨888, (2 ^ 564) ||| (2 ^ 1084) ||| (2 ^ 101364) ||| (2 ^ 283324), [2, 7]⟩,
  ⟨939, decodePositions 8 0xea561cc5a3947bf2087d8e59008509ed913d06, [0, 3, 6, 8, 9]⟩,
  ⟨946, decodePositions 8 0x8041cad5c10bfb206f70a2d8144501fb80024e, [2, 3, 6, 8, 9]⟩,
  ⟨1016, (2 ^ 61069) ||| (2 ^ 174364), [4, 5]⟩,
  ⟨1039, (2 ^ 101485) ||| (2 ^ 161965) ||| (2 ^ 278561) ||| (2 ^ 460001), [3, 6]⟩,
  ⟨1048, (2 ^ 101389) ||| (2 ^ 161869) ||| (2 ^ 274097) ||| (2 ^ 455537), [3, 6]⟩,
  ⟨1050, decodePositions 54 0x399ecf30cde4debc80a77124ec625ceedd9ddaf3bb2e7764ab11b56232ac44d58878d89b1b12e3608c6c0d8c73b16db62db4c1d89802caf4665e746bc4b577bd2b6855681eac79158c52a4f253bd29f64d3ec987d924fb239a789316ca54154a33e93dd1278d24066c80ca8f8e91dbda3b7ac76d78eda90a0dc141ac283285064, [0, 1, 3, 6, 8, 9]⟩,
  ⟨1111, decodePositions 10 0x25df6cab0c955f32aa562e26b163a167d4280e4501409fc0, [0, 1, 2, 4, 8, 9]⟩,
  ⟨1120, decodePositions 8 0xec3dbd7d93982a7210d303625fbb4a24913dba, [3, 6]⟩,
  ⟨1131, decodePositions 10 0x3a0dc731c8e52afc839e775a4ee4c4f168630309eb313d52, [0, 3, 6, 8, 9]⟩,
  ⟨1138, decodePositions 6 0x12adc229ee42fde81bf828ba0510c, [4, 8, 9]⟩,
  ⟨1177, (2 ^ 60950) ||| (2 ^ 202070), [3, 7]⟩,
  ⟨1182, decodePositions 8 0x449127a654f4c41dfa11d312292844fff09ffb, [4, 5]⟩,
  ⟨1193, decodePositions 8 0x9cc39394b2514eca1300a83a14ac0286905096, [2, 7]⟩,
  ⟨1197, decodePositions 6 0x30602d1fc59dcfd2091419e28027e, [2, 3, 4, 5]⟩,
  ⟨1203, (2 ^ 1421) ||| (2 ^ 283661) ||| (2 ^ 383700), [2, 7]⟩,
  ⟨1208, (2 ^ 600) ||| (2 ^ 16505) ||| (2 ^ 101400) ||| (2 ^ 460025), [3, 6]⟩,
  ⟨1225, (2 ^ 81349) ||| (2 ^ 93578) ||| (2 ^ 128873) ||| (2 ^ 133898), [0, 1]⟩,
  ⟨1245, (2 ^ 20617) ||| (2 ^ 21580) ||| (2 ^ 465100) ||| (2 ^ 471341), [0, 1]⟩,
  ⟨1259, (2 ^ 101438) ||| (2 ^ 323198) ||| (2 ^ 334781) ||| (2 ^ 455741), [3, 6]⟩,
  ⟨1286, (2 ^ 40945) ||| (2 ^ 54961) ||| (2 ^ 310277) ||| (2 ^ 314657), [0, 1]⟩,
  ⟨1291, decodePositions 15 0x1b8d16ed58c02315298a9181514d89f75d3ee907db44fb5998c310a292144e82880050bf, [0, 1, 3, 6, 8, 9]⟩,
  ⟨1303, decodePositions 8 0xeadd1d59f797947213d30ea25df94a1ad13d8a, [3, 6]⟩,
  ⟨1312, decodePositions 12 0xbb5952f076559e4ab2595593036f53c450fa3d16774280244ff809f98, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨1355, (2 ^ 458) ||| (2 ^ 16312) ||| (2 ^ 101258) ||| (2 ^ 459832), [3, 6]⟩,
  ⟨1370, (2 ^ 81975) ||| (2 ^ 82599) ||| (2 ^ 465015) ||| (2 ^ 465639), [2, 4, 5, 7]⟩,
  ⟨1386, decodePositions 56 0xdc491b883b71066db42db681b667368b56d168da267b44c76897ed12eda25bb44a7672f6ce5cd04e5a09aed38659668b2c65658ae9e3653c64975992a8a254f94a9eb6ef2cd8fb1b1f2363aa3ca64794acd47b9a8ee34f0c67c7ccf8b19eda316de62db4c5b598b6a316d262d94c59998b2a3140e627f8596b09f2c13e4827ba8283605064, [0, 1, 3, 6, 8, 9]⟩,
  ⟨1397, (2 ^ 386) ||| (2 ^ 1145) ||| (2 ^ 263225) ||| (2 ^ 283385), [2, 7]⟩,
  ⟨1436, (2 ^ 61166) ||| (2 ^ 141806) ||| (2 ^ 154157) ||| (2 ^ 444206), [4, 5]⟩,
  ⟨1441, decodePositions 6 0xa15d141e2276604ec304ed809d8c, [8, 9]⟩,
  ⟨1446, decodePositions 6 0xbde31737a284105028052440a320, [8, 9]⟩,
  ⟨1452, decodePositions 7 0x124dd22a882baf44f92073ad0989a0f2d0, [2, 4, 5, 7]⟩,
  ⟨1495, decodePositions 8 0x2ae1053244a60c9422c17310292b0523e8a462, [0, 1, 8, 9]⟩,
  ⟨1509, (2 ^ 72402) ||| (2 ^ 102505) ||| (2 ^ 142825), [4, 5]⟩,
  ⟨1519, decodePositions 8 0x2fa1a55c20a116141b61abf42e62057f90a4ac, [4, 5]⟩,
  ⟨1528, (2 ^ 203318) ||| (2 ^ 266802) ||| (2 ^ 384758) ||| (2 ^ 448242), [2, 3, 4, 5]⟩,
  ⟨1540, (2 ^ 1122), [3]⟩,
  ⟨1547, (2 ^ 76737) ||| (2 ^ 102530), [4, 5]⟩,
  ⟨1563, decodePositions 6 0x1b4edb693328536507cc9e4913c82, [8, 9]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows1_checked : fifthRows1.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows1_sound : ∀ c, RowSound 5 c (savedLayer fifthRows1 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows1_checked

def fifthRows2 : List RecordedRow := [
  ⟨1574, (2 ^ 41946) ||| (2 ^ 42362), [8, 9]⟩,
  ⟨1592, (2 ^ 41977) ||| (2 ^ 55981) ||| (2 ^ 230803) ||| (2 ^ 237103), [0, 1]⟩,
  ⟨1604, (2 ^ 102457) ||| (2 ^ 142777) ||| (2 ^ 153283) ||| (2 ^ 203257), [4, 5]⟩,
  ⟨1606, decodePositions 7 0x11c74d2549a2db93f7a87ef3c2aa105538, [0, 1]⟩,
  ⟨1661, decodePositions 10 0x279464f2848aa18c2a5d7e6fae8235b09e50c18a0c50f2c4, [0, 4, 7, 8]⟩,
  ⟨1669, decodePositions 14 0x2ef63494576b2ae9b45d16e321e5643caa8794d0f278f2c60aa98155242aa285544, [2, 5]⟩,
  ⟨1709, decodePositions 11 0x1b604671b8cb0d5961a32c1d58d028ffd11aa7a2919452058a405, [2, 5]⟩,
  ⟨1710, (2 ^ 1441) ||| (2 ^ 16468) ||| (2 ^ 102241) ||| (2 ^ 278548), [4, 5]⟩,
  ⟨1717, decodePositions 12 0xa64633cb9622f8bffa17edaaf8c95e248abc312e63a52ef4a22a94185, [4, 7]⟩,
  ⟨1725, (2 ^ 102301) ||| (2 ^ 142621) ||| (2 ^ 153147) ||| (2 ^ 274107), [4, 5]⟩,
  ⟨1740, (2 ^ 41821) ||| (2 ^ 43021), [0, 1]⟩,
  ⟨1751, decodePositions 5 0x4725a66eb492c69168e823da, [0, 1]⟩,
  ⟨1800, decodePositions 6 0x103d49fca5285ec5069802ee005a6, [0, 2, 4, 5, 8]⟩,
  ⟨1820, (2 ^ 455593), [2]⟩,
  ⟨1828, (2 ^ 65444) ||| (2 ^ 267044) ||| (2 ^ 287204) ||| (2 ^ 448484), [2, 3, 4, 5]⟩,
  ⟨1833, decodePositions 8 0x6fb90df381bbc1368042f1aa55680a06213d7e, [4, 5]⟩,
  ⟨1875, decodePositions 8 0x9e5f93c55229ea31a7c2887c50a38a10114052, [2, 4, 6, 8, 9]⟩,
  ⟨1882, decodePositions 8 0xd25f5a4ac3488068f9a0b08a156f02a7485414, [3, 6]⟩,
  ⟨1886, (2 ^ 306645) ||| (2 ^ 306929) ||| (2 ^ 306944) ||| (2 ^ 311684), [0, 1, 8, 9]⟩,
  ⟨1891, decodePositions 13 0x5fc84a20893caa525c222de9240da41f5c83d6906991eac23d09c79fe8f2d7, [0, 1, 3, 4, 8, 9]⟩,
  ⟨1920, decodePositions 6 0x104891fce23bc40764d0519009e34, [0, 1]⟩,
  ⟨1940, (2 ^ 210914) ||| (2 ^ 291554), [1]⟩,
  ⟨1951, (2 ^ 1778) ||| (2 ^ 16558) ||| (2 ^ 102578), [4]⟩,
  ⟨1971, decodePositions 10 0x3acb874b06e6f9dcb70279764f2e4283d4500d80376006e4, [0, 2, 3, 6]⟩,
  ⟨1978, decodePositions 21 0x412f6634cc8e9d917131d5973ab1c73fb8d3631a696348be64b98c96e991a1322d4642bcc84b9906f31e7262c3cc5830ff76, [0, 1, 4, 5, 8, 9]⟩,
  ⟨1982, (2 ^ 41884) ||| (2 ^ 42422) ||| (2 ^ 228395) ||| (2 ^ 228942), [8, 9]⟩,
  ⟨1987, (2 ^ 21598) ||| (2 ^ 21876) ||| (2 ^ 351677) ||| (2 ^ 351989), [0, 1]⟩,
  ⟨1994, (2 ^ 1409) ||| (2 ^ 1620) ||| (2 ^ 162900) ||| (2 ^ 263489), [3, 6]⟩,
  ⟨2039, decodePositions 8 0x5d262b53d565852ca90172b42967451e50a350, [0, 1, 8, 9]⟩,
  ⟨2076, decodePositions 6 0x384f761dae927dcc66095db70f242, [2, 4, 5, 7]⟩,
  ⟨2089, (2 ^ 1318) ||| (2 ^ 1526) ||| (2 ^ 102326) ||| (2 ^ 444838), [3, 6]⟩,
  ⟨2116, decodePositions 11 0x1ab4eb445567e0fcf7feedb79169222ce22869e504fc02f2005a2, [2, 4, 5, 7, 8]⟩,
  ⟨2121, decodePositions 6 0x382542b6284ced08b4782014005de, [2, 3, 4, 5]⟩,
  ⟨2144, (2 ^ 82346) ||| (2 ^ 96206) ||| (2 ^ 472962) ||| (2 ^ 479068), [0, 1]⟩,
  ⟨2158, decodePositions 8 0xb59a566db2cd3dd99261711c2937051fd0a388, [0, 1, 8, 9]⟩,
  ⟨2191, decodePositions 8 0x310d45f964bd0013e001b90029948529d0a080, [2, 7]⟩,
  ⟨2200, (2 ^ 221418) ||| (2 ^ 264338) ||| (2 ^ 402858) ||| (2 ^ 445778), [2, 3, 4, 7]⟩,
  ⟨2232, decodePositions 35 0x16a872cf6e5966cb273d64e72c9cdd939997bb92a31253af4a75c1d5bc38a986a2f0cef6176102d00c5a000b13315f9c2b3f854270a7d614f0429da853170a35e140a627ba04f4b09e0613bc4277284ec489d81, [0, 1, 2, 3, 4, 5, 7, 8, 9]⟩,
  ⟨2270, decodePositions 8 0x1adc429d0450f68a08013854260002996851c0, [0, 1, 8, 9]⟩,
  ⟨2281, decodePositions 22 0x2ec125c1a4b3f0967452cd2259714b294d65292ca51d94a1b28fb650eaca0fd94081c69c2f13852030a02e13da4279a44f3289e1b, [3, 4, 6, 8, 9]⟩,
  ⟨2297, decodePositions 21 0x53aa49eaad27492048b1d8642682449b5c93671269e24c34495648f2f11cbd2026c3d67c78bc0f0561dafa3b52476978ed26, [0, 1, 2, 7, 8, 9]⟩,
  ⟨2307, decodePositions 10 0x3639d3835e6f046ddfb9bb5b99f9f1542428684501e8a009, [0, 1, 2, 4, 8, 9]⟩,
  ⟨2314, decodePositions 8 0xbadf172e9edb4959f5f1c42a29af0528b0a03a, [3, 6]⟩,
  ⟨2343, decodePositions 8 0xae8a159c8eade9d44501ae2029c40518c0a1ad, [0, 1, 8, 9]⟩,
  ⟨2361, decodePositions 8 0xd5a5da99f33f0de79bc1bf1a2976c521b0a17c, [0, 1, 8, 9]⟩,
  ⟨2455, decodePositions 12 0xd960b8418e2a82bb083734cee6989ca61aae2315bba29cd452070a404, [2, 5]⟩,
  ⟨2464, decodePositions 12 0xc4d07160d604babb08776104ea04dcd319d8031621a29cf8539a0a405, [4, 7]⟩,
  ⟨2466, decodePositions 58 0x33c6b678ccbb69b6a782d4edda70fb3db756c82ad8dcaa25940ad281324f54c6edf70540e0a6dbfe7b779b667c6ccf8599ef333dd667b8ccf69995bb32b266226cc439946fb28da64ee6c7b1d8eb1b1d5e3f1c07e36c8180102fe2005a3e4a07c930f7811deae3bd5477a90ef511dea03bd3876d60edaa1d9003b1f855328a0961411827ba428eb051cc, [0, 1, 3, 6, 8, 9]⟩,
  ⟨2502, decodePositions 8 0x4357686588fc7b9de451bcc4296b451a28a0bd, [0, 1, 8, 9]⟩,
  ⟨2527, decodePositions 8 0x79494f1d29dd303b661184fa29b80517089f56, [2, 7]⟩,
  ⟨2536, (2 ^ 120740) ||| (2 ^ 181220) ||| (2 ^ 221540) ||| (2 ^ 402980), [2, 3, 4, 7]⟩,
  ⟨2582, (2 ^ 230216) ||| (2 ^ 233027) ||| (2 ^ 240596) ||| (2 ^ 241650), [0, 1, 8, 9]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows2_checked : fifthRows2.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows2_sound : ∀ c, RowSound 5 c (savedLayer fifthRows2 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows2_checked

def fifthRows3 : List RecordedRow := [
  ⟨2587, decodePositions 22 0x2fca446f8880732a5c209590125352425c4101881e0100f91eacc3c5b078268f0121e0203bffc77fb0efc11db0c3b5001084003d9, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨2604, (2 ^ 215766) ||| (2 ^ 263798) ||| (2 ^ 397206) ||| (2 ^ 445238), [2, 3, 4, 5]⟩,
  ⟨2615, decodePositions 8 0x5f82cbc4dd6fc8ac7a8170a2290d851640a068, [4, 5]⟩,
  ⟨2624, decodePositions 12 0x8a21500929c1973781e6efe6dda1d9497a8baf153c4285c4501c8a00d, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨2638, decodePositions 8 0xb81216fc3ada9fd9f2f1d59a291f0516b0a00a, [3, 6]⟩,
  ⟨2672, (2 ^ 230360) ||| (2 ^ 234080) ||| (2 ^ 235914) ||| (2 ^ 238763), [0, 1, 8, 9]⟩,
  ⟨2686, decodePositions 22 0x36414df9d88e0309236115749ab5826a7c4b7848b88103a6206c04032479e20f30e1e0be3c15878288efbd1df643bec076930ece0, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨2721, (2 ^ 81660) ||| (2 ^ 97886) ||| (2 ^ 424380) ||| (2 ^ 439532), [0, 1]⟩,
  ⟨2735, (2 ^ 20904) ||| (2 ^ 21572) ||| (2 ^ 182184) ||| (2 ^ 190409), [0, 1]⟩,
  ⟨2736, decodePositions 24 0xbaf8970512d59259fe4b396966792cbba5960cb295b65262ca3559446b28896510eca20d93ef19ffc2efb8539b09fce13d9227b144f5109e4b, [0, 1, 2, 3, 6, 8, 9]⟩,
  ⟨2756, decodePositions 21 0x6cb6690c88ab7109c0b9380e26fec4db889b4e9326e25bf2481e8806b0f3e81e65e3bfd876c78ed861da323b3b41be2006e6, [0, 1, 4, 5, 8, 9]⟩,
  ⟨2760, decodePositions 16 0xb9cd16eae2c8f858f20b14e1627e2c4d25898c1c4d033ae052f80a32013ce0277e04ed209d8c, [2, 4, 5, 7]⟩,
  ⟨2771, decodePositions 8 0xb98337062edce75aa861bd242935451c68a15a, [0, 1, 8, 9]⟩,
  ⟨2775, decodePositions 8 0xbaf2774f4adb08dab161ac2c29914510e8a12a, [0, 1, 8, 9]⟩,
  ⟨2780, decodePositions 56 0xe67b5c9bdafc4f5f60abde0b7bc0ef7815ef00bdac77b572f6195e386bc4437887ef10f5e21cbb6a56a86acf50d9e9fb3a6d2a2fa500949ee993dcb18e79e8cd3c4b6705b4ddd85bbafb75f662a4cb40f963c91467e27ba44326885bb90b71216dc42db480170f8ea1ef043bd3876f78ede81d90e3b204763f0ec7d151fc281484f9489f25, [0, 1, 3, 6, 8, 9]⟩,
  ⟨2788, (2 ^ 114920) ||| (2 ^ 175400) ||| (2 ^ 215720) ||| (2 ^ 397160), [2, 3, 4, 5]⟩,
  ⟨2793, decodePositions 8 0xe7c6fca44b8d6cf19041b6042946451a209f3e, [4, 5]⟩,
  ⟨2883, (2 ^ 708) ||| (2 ^ 1806) ||| (2 ^ 384846), [4, 5]⟩,
  ⟨2892, decodePositions 6 0x524409e701320c1cff82ae404fb0, [0, 1]⟩,
  ⟨2903, (2 ^ 211134) ||| (2 ^ 291774), [1]⟩,
  ⟨2932, (2 ^ 1818) ||| (2 ^ 2186), [3]⟩,
  ⟨2943, (2 ^ 62605) ||| (2 ^ 120258), [2, 7]⟩,
  ⟨2971, decodePositions 8 0x1874a30af852560a4a70abd81579c2abb05408, [0, 1, 8, 9]⟩,
  ⟨2981, (2 ^ 284216) ||| (2 ^ 385016), [3, 7]⟩,
  ⟨2984, decodePositions 8 0x1c9b4292b0525389ff210e7017f642af6055e7, [4, 5]⟩,
  ⟨2989, decodePositions 8 0x1cf8c39b5850f68a0800acf0158d42996851c0, [2, 7]⟩,
  ⟨2998, (2 ^ 296696) ||| (2 ^ 397496), [2, 4]⟩,
  ⟨3042, decodePositions 8 0xb56c36ad4ec7a2d8e940adba15a682a42853d4, [0, 1, 8, 9]⟩,
  ⟨3050, (2 ^ 1999) ||| (2 ^ 282780) ||| (2 ^ 385039), [4, 5]⟩,
  ⟨3054, (2 ^ 1801) ||| (2 ^ 7039) ||| (2 ^ 62281) ||| (2 ^ 390079), [3, 6]⟩,
  ⟨3077, decodePositions 5 0x5dfd42888450a48a0ff1404e, [4, 8, 9]⟩,
  ⟨3080, (2 ^ 306632) ||| (2 ^ 306641) ||| (2 ^ 306933), [0, 8, 9]⟩,
  ⟨3085, decodePositions 8 0xd23b5a41c3476068e7a0aff815c942b2a053c9, [3, 6]⟩,
  ⟨3094, decodePositions 11 0x17f690951c907d120d3e41a047a018f2ef1e5a23c6e412b2007e1, [0, 1, 3, 8, 9]⟩,
  ⟨3100, (2 ^ 163316) ||| (2 ^ 264116), [9]⟩,
  ⟨3105, (2 ^ 21624) ||| (2 ^ 22196) ||| (2 ^ 465144) ||| (2 ^ 475759), [8, 9]⟩,
  ⟨3110, (2 ^ 2030) ||| (2 ^ 19579) ||| (2 ^ 264110), [2, 7]⟩,
  ⟨3127, decodePositions 8 0x7ac04f0b65dca33b9341705a2971852da0a3ed, [0, 1, 8, 9]⟩,
  ⟨3158, (2 ^ 42061) ||| (2 ^ 42247) ||| (2 ^ 313365) ||| (2 ^ 321089), [8, 9]⟩,
  ⟨3163, decodePositions 8 0xac22b57eaeae79d5ce90ac381585c2a668536e, [0, 1, 8, 9]⟩,
  ⟨3245, (2 ^ 2035) ||| (2 ^ 2460) ||| (2 ^ 163315) ||| (2 ^ 264540), [3, 6]⟩,
  ⟨3254, (2 ^ 2040) ||| (2 ^ 19627) ||| (2 ^ 62520) ||| (2 ^ 221227), [2, 7]⟩,
  ⟨3288, (2 ^ 804) ||| (2 ^ 1807) ||| (2 ^ 61284) ||| (2 ^ 163087), [2, 7]⟩,
  ⟨3296, (2 ^ 42385) ||| (2 ^ 53521) ||| (2 ^ 231151) ||| (2 ^ 234631), [0, 1]⟩,
  ⟨3310, decodePositions 8 0xbc0a31ccbcfe981fd2b0adb415b40125780811, [0, 1]⟩,
  ⟨3313, (2 ^ 445166), [8]⟩,
  ⟨3327, (2 ^ 2078) ||| (2 ^ 14755) ||| (2 ^ 62558) ||| (2 ^ 216355), [4, 5]⟩,
  ⟨3329, (2 ^ 21806) ||| (2 ^ 22291) ||| (2 ^ 183571) ||| (2 ^ 186767), [8, 9]⟩,
  ⟨3339, (2 ^ 410) ||| (2 ^ 1867) ||| (2 ^ 163147) ||| (2 ^ 384907), [4, 5]⟩,
  ⟨3343, (2 ^ 62570) ||| (2 ^ 208555) ||| (2 ^ 284330) ||| (2 ^ 389995), [3, 6]⟩,
  ⟨3362, decodePositions 8 0xd969d77f193ec30f30e011e201ef403488056d, [0, 1, 2, 4, 8, 9]⟩,
  ⟨3371, decodePositions 8 0xb4ad5673c6ce60d9b911891a29c1452f58a5da, [3, 6]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows3_checked : fifthRows3.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows3_sound : ∀ c, RowSound 5 c (savedLayer fifthRows3 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows3_checked

def fifthRows4 : List RecordedRow := [
  ⟨3375, decodePositions 7 0x11a9a9eb793cced29a6450d640df50085a, [0, 1, 3, 4]⟩,
  ⟨3378, (2 ^ 129850) ||| (2 ^ 129908) ||| (2 ^ 130508) ||| (2 ^ 130870), [1, 8, 9]⟩,
  ⟨3409, (2 ^ 1070) ||| (2 ^ 2120) ||| (2 ^ 61550) ||| (2 ^ 203720), [2, 7]⟩,
  ⟨3420, (2 ^ 42181) ||| (2 ^ 43081), [0, 1]⟩,
  ⟨3431, decodePositions 6 0x23a283395049a208ba1412e800745, [0, 1]⟩,
  ⟨3436, (2 ^ 2132) ||| (2 ^ 2270) ||| (2 ^ 102932) ||| (2 ^ 445790), [3, 6]⟩,
  ⟨3446, (2 ^ 175807), [5]⟩,
  ⟨3465, decodePositions 8 0xe5985c8fd791f6f18f816e04294e0527a8a338, [0, 1, 8, 9]⟩,
  ⟨3507, (2 ^ 82658) ||| (2 ^ 93698) ||| (2 ^ 473250) ||| (2 ^ 476500), [0, 1]⟩,
  ⟨3514, decodePositions 8 0xb5c5d66a0accea5991f16e642964852720a380, [0, 1, 8, 9]⟩,
  ⟨3533, decodePositions 8 0xd95193cd62790627d58284ac50948a0891410e, [8, 9]⟩,
  ⟨3535, (2 ^ 2029) ||| (2 ^ 14480) ||| (2 ^ 62509), [4, 5]⟩,
  ⟨3541, (2 ^ 21708) ||| (2 ^ 22040) ||| (2 ^ 434423) ||| (2 ^ 441959), [8, 9]⟩,
  ⟨3555, (2 ^ 1868) ||| (2 ^ 61382), [2, 7]⟩,
  ⟨3575, (2 ^ 1862) ||| (2 ^ 6992) ||| (2 ^ 62342) ||| (2 ^ 390032), [3, 6]⟩,
  ⟨3578, (2 ^ 60926) ||| (2 ^ 202046), [3, 5]⟩,
  ⟨3587, decodePositions 8 0xd55d1a0dd341ae679b01a550293ec52750a170, [2, 7]⟩,
  ⟨3591, decodePositions 6 0x312455384a9e6d526b2826250076a, [2, 3, 4, 7]⟩,
  ⟨3594, decodePositions 8 0xb83bd6f692c88fd90a10acbe1578429aa8507e, [4, 5]⟩,
  ⟨3604, decodePositions 7 0x783c0a20b1408611ec21d574045600876, [0, 2, 3, 4, 7, 8]⟩,
  ⟨3609, (2 ^ 177825) ||| (2 ^ 460065), [2, 4]⟩,
  ⟨3624, (2 ^ 62676) ||| (2 ^ 102996) ||| (2 ^ 174000) ||| (2 ^ 294960), [2, 4]⟩,
  ⟨3629, (2 ^ 22368) ||| (2 ^ 34966) ||| (2 ^ 82848) ||| (2 ^ 95737), [0, 1]⟩,
  ⟨3646, (2 ^ 20916) ||| (2 ^ 22486) ||| (2 ^ 81396) ||| (2 ^ 90525), [0, 1]⟩,
  ⟨3651, (2 ^ 162694) ||| (2 ^ 263494), [9]⟩,
  ⟨3658, (2 ^ 21574) ||| (2 ^ 22368) ||| (2 ^ 82848) ||| (2 ^ 97185), [8, 9]⟩,
  ⟨3752, (2 ^ 103177), [2]⟩,
  ⟨3767, decodePositions 8 0x98357305da517c4a23b0b102160482a3c053bb, [0, 1, 8, 9]⟩,
  ⟨3773, decodePositions 9 0x761e6e8ac1cc0627aae4f554288b450a9804ae00954, [3, 4, 6]⟩,
  ⟨3776, (2 ^ 41584) ||| (2 ^ 42722) ||| (2 ^ 228083) ||| (2 ^ 229254), [8, 9]⟩,
  ⟨3781, decodePositions 21 0x5e1968be8d04218e22b9c44e377bc69b3cd22b1a43e3263e64bbcc970991a73211c641a4c79a98efa3155e62a98086300956, [0, 1, 2, 7, 8, 9]⟩,
  ⟨3790, (2 ^ 22164) ||| (2 ^ 22462) ||| (2 ^ 352301) ||| (2 ^ 352613), [0, 1]⟩,
  ⟨3809, (2 ^ 62702) ||| (2 ^ 143342) ||| (2 ^ 148515) ||| (2 ^ 390435), [3, 6]⟩,
  ⟨3818, (2 ^ 103310) ||| (2 ^ 446030), [8]⟩,
  ⟨3834, (2 ^ 21473) ||| (2 ^ 22670) ||| (2 ^ 243233) ||| (2 ^ 247103), [8, 9]⟩,
  ⟨3875, (2 ^ 82909) ||| (2 ^ 98184) ||| (2 ^ 352505) ||| (2 ^ 360264), [0, 1]⟩,
  ⟨3882, (2 ^ 20605) ||| (2 ^ 22475) ||| (2 ^ 244235) ||| (2 ^ 249569), [0, 1]⟩,
  ⟨3892, (2 ^ 62641) ||| (2 ^ 143281) ||| (2 ^ 148465) ||| (2 ^ 390385), [3, 6]⟩,
  ⟨3920, (2 ^ 41647) ||| (2 ^ 42661) ||| (2 ^ 315953) ||| (2 ^ 318501), [8, 9]⟩,
  ⟨3934, decodePositions 8 0xac20f57e86af2ed5e4f0af0a15e082a600535f, [0, 1, 8, 9]⟩,
  ⟨3940, (2 ^ 102961) ||| (2 ^ 143281) ||| (2 ^ 153170) ||| (2 ^ 274130), [2, 7]⟩,
  ⟨3945, (2 ^ 2221) ||| (2 ^ 16496) ||| (2 ^ 103021) ||| (2 ^ 278576), [2, 7]⟩,
  ⟨3950, decodePositions 12 0xda9c3787d667b0cae0595b4b2b6862f70a7fb51d83a29cec539a8a6d5, [4, 7]⟩,
  ⟨3955, decodePositions 13 0x6cdd57ee6afa305f1c2bc1615504264c54c49e94e2d2896a50794191080955, [2, 5]⟩,
  ⟨3962, decodePositions 8 0x8a75d013b98e53192e6011e201ef403488056d, [0, 1, 2, 4, 8, 9]⟩,
  ⟨3971, decodePositions 6 0x2848b4f5927b024f3864a73514491, [0, 1, 2]⟩,
  ⟨3975, decodePositions 8 0xb4d2d672f6cddcd9b95186da29c4853858a5e5, [3, 6]⟩,
  ⟨3978, (2 ^ 130208) ||| (2 ^ 130270) ||| (2 ^ 130450) ||| (2 ^ 130808), [1, 8, 9]⟩,
  ⟨3996, (2 ^ 203858) ||| (2 ^ 266286) ||| (2 ^ 385298) ||| (2 ^ 447726), [2, 3, 4, 7]⟩,
  ⟨4007, decodePositions 8 0x9cc1136f5656d74a1002f32a58748a1e913ec0, [2, 7]⟩,
  ⟨4036, decodePositions 10 0x2c48d54b3aa885f4ff7d17fa22fb2288de5007c045a00872, [2, 4, 5, 7, 8]⟩,
  ⟨4041, decodePositions 6 0x37a152a5aa4add48bfb817d5008ae, [2, 3, 4, 7]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows4_checked : fifthRows4.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows4_sound : ∀ c, RowSound 5 c (savedLayer fifthRows4 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows4_checked

def fifthRows5 : List RecordedRow := [
  ⟨4118, (2 ^ 103298) ||| (2 ^ 294367), [2, 7]⟩,
  ⟨4120, (2 ^ 62978) ||| (2 ^ 208903) ||| (2 ^ 284738) ||| (2 ^ 390343), [3, 6]⟩,
  ⟨4149, decodePositions 8 0x710dee1ecdb5e836bc30b0a01610c2a9685389, [0, 1, 8, 9]⟩,
  ⟨4157, decodePositions 11 0x1787f27ade4f5b463a68c4bfd7ba3aeadb5aa3e788d8a25d13fd6, [0, 2, 3, 5, 8]⟩,
  ⟨4165, decodePositions 12 0x9020ed181d058320b054160682bfc2c3e058790b0ea161d01943809b6, [4, 7]⟩,
  ⟨4207, decodePositions 8 0xb9b6b7323ae45cd92e02fe6a581a8a2301426a, [2, 7]⟩,
  ⟨4216, (2 ^ 64544) ||| (2 ^ 266144) ||| (2 ^ 286304) ||| (2 ^ 447584), [2, 3, 4, 7]⟩,
  ⟨4267, (2 ^ 103250) ||| (2 ^ 325010) ||| (2 ^ 334544) ||| (2 ^ 385490), [2, 7]⟩,
  ⟨4284, (2 ^ 62918) ||| (2 ^ 214274) ||| (2 ^ 294914) ||| (2 ^ 385478), [4, 7]⟩,
  ⟨4299, decodePositions 8 0x9e9893c2820230192842879450f189fcf13f9a, [8, 9]⟩,
  ⟨4304, (2 ^ 2425) ||| (2 ^ 16289) ||| (2 ^ 103225) ||| (2 ^ 385465), [2, 7]⟩,
  ⟨4306, (2 ^ 21344) ||| (2 ^ 22404) ||| (2 ^ 437015) ||| (2 ^ 439367), [8, 9]⟩,
  ⟨4325, (2 ^ 828) ||| (2 ^ 1089) ||| (2 ^ 202428) ||| (2 ^ 263169), [4, 5]⟩,
  ⟨4347, (2 ^ 20916) ||| (2 ^ 36394) ||| (2 ^ 81396) ||| (2 ^ 96445), [8, 9]⟩,
  ⟨4354, (2 ^ 177514) ||| (2 ^ 278314), [9]⟩,
  ⟨4368, decodePositions 20 0xe67bdc9bea776b4eed27a33cb61e8c16d17a5e2de845a658a8c1951802855c500f89f8f13ebe276064ec00016b002d2, [0, 2, 3, 4, 5, 7, 9]⟩,
  ⟨4423, decodePositions 8 0x2f4005ceb4a13a93e001bf5a379186e400a080, [0, 1, 8, 9]⟩,
  ⟨4433, (2 ^ 61430) ||| (2 ^ 119181), [2, 7]⟩,
  ⟨4446, (2 ^ 245026) ||| (2 ^ 251494) ||| (2 ^ 258586) ||| (2 ^ 259114), [0, 1, 9]⟩,
  ⟨4461, decodePositions 21 0x6d0a2bb8333e08a77ec9c7b93844a6ef44d2009a1863429e68524d0a019e793234263734c6b798b063158062a7cc54c8f862, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨4500, (2 ^ 173386) ||| (2 ^ 274186), [9]⟩,
  ⟨4511, (2 ^ 81600) ||| (2 ^ 85190) ||| (2 ^ 343680) ||| (2 ^ 354826), [8, 9]⟩,
  ⟨4516, (2 ^ 926) ||| (2 ^ 1306) ||| (2 ^ 61786) ||| (2 ^ 202526), [4, 5]⟩,
  ⟨4523, decodePositions 5 0x52c1d87fbaad874200e803e6, [8, 9]⟩,
  ⟨4527, (2 ^ 81638) ||| (2 ^ 87804) ||| (2 ^ 429911) ||| (2 ^ 430524), [8, 9]⟩,
  ⟨4550, (2 ^ 81650) ||| (2 ^ 100357) ||| (2 ^ 186683) ||| (2 ^ 193041), [8, 9]⟩,
  ⟨4555, decodePositions 15 0x17b2ee803dceff28c5f7050ede7a8bc6e378af2ef42d8bb915c7a291944fbc49ec48f032, [0, 1, 3, 6, 8, 9]⟩,
  ⟨4571, decodePositions 8 0xd906afc2c5eff4ab6412b87a4fc542020803b5, [8, 9]⟩,
  ⟨4575, decodePositions 8 0xd912b46ba6780abf1417bf72a93a4ae4e93eb5, [8, 9]⟩,
  ⟨4580, decodePositions 58 0x399eaf1611d9f93674e6ca82d94c9b298b2c3e65462ca8899510b080860f7bc1ef583de507bc60ec6c14e18276b031c60583c0b05813470268604cf4099d802daf12e5de42b82d56caa6d9535b288ad8795a08a9e434d50c9a7853410668200d03f1a07d33db2676b4cb3498cd3319a262d94c50198a00313fc627f4adca93dd117c2a2824c50468a051, [0, 1, 3, 6, 8, 9]⟩,
  ⟨4621, (2 ^ 61525) ||| (2 ^ 263125) ||| (2 ^ 323605) ||| (2 ^ 341062), [2, 7]⟩,
  ⟨4679, decodePositions 8 0x9be21302ee544aca3102f9a05bdd4a06813e3d, [0, 1, 8, 9]⟩,
  ⟨4704, (2 ^ 245074) ||| (2 ^ 251206) ||| (2 ^ 256186) ||| (2 ^ 256414), [0, 1, 9]⟩,
  ⟨4724, decodePositions 21 0x6d0d28b5a4c5ca4e5449c5d937bda694b4d0931a11f3423268380cf249906931b3e634f4c56798ac93154c629800629003a9, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨4732, (2 ^ 283594) ||| (2 ^ 384394), [3, 5]⟩,
  ⟨4737, decodePositions 8 0x73628e5b79b2d1b65280a8141488c28d405132, [4, 5]⟩,
  ⟨4740, (2 ^ 300874) ||| (2 ^ 401674), [2, 4]⟩,
  ⟨4751, decodePositions 8 0xb0715521da9f59d3e801ac5a293d450b98a140, [2, 7]⟩,
  ⟨4781, decodePositions 10 0x2780a4efbc60a06bcde96cbb93f1a27d9c149d8020a003bc, [3, 4, 6, 9]⟩,
  ⟨4789, decodePositions 14 0x3799d51aba9df6d0b9e92afd22af63aaec75188e95a9bea13255a64144c6c918d90, [0, 1, 2, 3, 8, 9]⟩,
  ⟨4807, decodePositions 8 0xb85dd6bad6caa0d91b42f4645d1b8a19a13f2d, [0, 1, 8, 9]⟩,
  ⟨4829, (2 ^ 81698) ||| (2 ^ 98269) ||| (2 ^ 186635) ||| (2 ^ 195213), [8, 9]⟩,
  ⟨4837, decodePositions 14 0x2f645c62cb79e42f1acde2a4bbcdb62f44572a8a47d13f2127b723c1880a2580422, [0, 1, 3, 6, 8, 9]⟩,
  ⟨4853, (2 ^ 1150) ||| (2 ^ 202622), [4, 5]⟩,
  ⟨4857, decodePositions 8 0x7364ce6665cbbb3663c2fa045c0d8a0fe93efc, [0, 1, 8, 9]⟩,
  ⟨4875, decodePositions 12 0x9e0393bed1da8b304725e756b96f96c8bad0a627d744f9b8020e003b4, [0, 3, 6, 9]⟩,
  ⟨4882, decodePositions 12 0xe08650fdc8e4549c41e387346d274c8be98f2931a64634c01fd900416, [0, 1, 3, 4, 8, 9]⟩,
  ⟨4945, (2 ^ 81458) ||| (2 ^ 95989) ||| (2 ^ 133655) ||| (2 ^ 136309), [8, 9]⟩,
  ⟨4959, (2 ^ 61298) ||| (2 ^ 220187) ||| (2 ^ 323378) ||| (2 ^ 341147), [2, 7]⟩,
  ⟨4961, decodePositions 6 0x28dbdcef3285e76a95ec17bd80332, [8, 9]⟩,
  ⟨4994, decodePositions 6 0x1646bac8773b71c4fc5c9f5b851ce, [2, 4, 9]⟩,
  ⟨4999, decodePositions 8 0x60f76c19ad74b9ad1132f35c5d158a18913eaa, [0, 1, 8, 9]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows5_checked : fifthRows5.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows5_sound : ∀ c, RowSound 5 c (savedLayer fifthRows5 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows5_checked

def fifthRows6 : List RecordedRow := [
  ⟨5008, decodePositions 8 0x5fb7ebf2ad740bad0e32f8fc5c078a0bd13eda, [0, 1, 8, 9]⟩,
  ⟨5010, decodePositions 54 0x399eb72026e2c25c52ab44db689b5d1367a26bef61bddb4ea7ba94f7469ee6d3dcc8c4ef14639e749bc65f78976ef21d93bbb168e5c4a6b687d6c3dad04752cc6a4e4549c7a8b5d516b6a27c944f82814b3d8ec7b1d4f6399ec6f32d5265a94c66918cd03165a62ca4adcb147e627ba44f1a8801b8ef4e0a3a81474428e6851cc, [0, 1, 3, 6, 8, 9]⟩,
  ⟨5044, decodePositions 6 0x2c8f858db8308845abf8a1b813f38, [8, 9]⟩,
  ⟨5052, decodePositions 6 0x1fd8d3f5e87c31cf618071340c4e0, [8, 9]⟩,
  ⟨5089, (2 ^ 245122) ||| (2 ^ 250918) ||| (2 ^ 253258) ||| (2 ^ 254242), [0, 1, 9]⟩,
  ⟨5105, decodePositions 21 0x6f4a2c42eb4d4d68e111d5973a8a675084ea0e9d41539fd272a3ce5051c90e3738a6e664dcca9b42934cc263ce4c6a091c62, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨5118, decodePositions 24 0xbab677243ae4865c90bb921371fb2e3245c204b732d6e412dc3a5b850b70716db06d62e5a1d01c20c375186e790d2f4197e232fbc639f0c222, [0, 1, 3, 6, 7, 8, 9]⟩,
  ⟨5133, decodePositions 21 0x5165aa1db91c572150d1ac9c26ad24d06c967b92c7e2573446ab88d561169820eec40e7c81b890362206c04024878bd0efb2, [0, 1, 4, 5, 8, 9]⟩,
  ⟨5167, decodePositions 48 0xd6f61ad95357586a514ba76572dc2e50b5ca14b93db7263ee425dc270b74656e4f6dc6b5b8d4b70ff6d3e6d2c1da251b09e55ed5ab5b956a167e5e0fc651f0d93e05630a645ee58b9f816a541cf6437dc06f0b0de141bbda3763c6e258d67019c64334f4666b0ccd4198fe323e45cc18b651, [0, 1, 2, 4, 5, 7, 8, 9]⟩,
  ⟨5212, decodePositions 8 0xba585688aecc8458dc72d74a54eaca1ff93f47, [2, 7]⟩,
  ⟨5217, (2 ^ 71242) ||| (2 ^ 272842) ||| (2 ^ 293002) ||| (2 ^ 454282), [2, 3, 4, 7]⟩,
  ⟨5244, decodePositions 8 0x7c34af64c5e4d5bc5671cf342d8ac58f38ac87, [0, 1, 8, 9]⟩,
  ⟨5281, (2 ^ 84562) ||| (2 ^ 89098) ||| (2 ^ 91198) ||| (2 ^ 99502), [0, 1, 8]⟩,
  ⟨5297, decodePositions 21 0x621eea6b5d471462508c48e9891cb11e361d2bc3973871770c106181ec2fc985d950b8ba13e8c18dd82963023855fd711c91, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨5316, decodePositions 8 0x7f4fafd8edede1bd8db1a9a83383864218c55b, [4, 5]⟩,
  ⟨5327, (2 ^ 109618) ||| (2 ^ 170098) ||| (2 ^ 210418) ||| (2 ^ 391858), [2, 3, 4, 5]⟩,
  ⟨5366, decodePositions 11 0x1838b26f84ccd9d9958d32944dfd6119c91ce4435acc69b48d33c, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨5371, decodePositions 8 0x7bd12f63c9e9c8bcf4a5f558bbc316d34ad391, [3, 6]⟩,
  ⟨5378, (2 ^ 71090) ||| (2 ^ 107065) ||| (2 ^ 167545) ||| (2 ^ 292850), [2, 3, 4, 7]⟩,
  ⟨5394, decodePositions 8 0xb7e4b6eb1ed0fcd97a07cd4af891ded393d8ef, [2, 7]⟩,
  ⟨5425, decodePositions 16 0xde54783c0e3e51c2de37d4f8f9f11f0f1bdf2b69486ab30ce041985032f8b85c72cb49211a63, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨5432, decodePositions 12 0x852fee10adbea0b7a936f51ccaf3cd107915ff1b4e23232c63a00c73b, [2, 3, 5]⟩,
  ⟨5441, decodePositions 8 0xc44874d80e8e71c7f636bb064748c2501830e3, [2, 4, 8, 9]⟩,
  ⟨5446, decodePositions 12 0xbf4576b876d5b65ab67b439f36e966447cc88a98dff1e72e15859abab, [3, 4, 7]⟩,
  ⟨5474, decodePositions 8 0x309be597c89ff793ea11cebe300f454db8a26f, [0, 1, 8, 9]⟩,
  ⟨5570, decodePositions 8 0x2d262577e8a08d93f8b197623265064388a39b, [4, 5]⟩,
  ⟨5586, (2 ^ 210554) ||| (2 ^ 273073) ||| (2 ^ 391994) ||| (2 ^ 454513), [2, 3, 4, 5]⟩,
  ⟨5621, decodePositions 8 0x5ea26bc649735dad0aa3095e59a5c9ff113f0a, [0, 1, 8, 9]⟩,
  ⟨5622, decodePositions 32 0xb9b8f72876e4db5c9b4b92bf722b2e1805c015b74c56e4cedc98db8cab71316ccc6d77dda2b61d40e39e086f700de081bbb4376cc6ed88db4319a6c334d066868ccaf197aa3227860448b924, [0, 1, 2, 4, 5, 7, 8, 9]⟩,
  ⟨5629, decodePositions 8 0xeb8efcf4ff9a69721fa7c246f6669e4afbc55a, [0, 1, 8, 9]⟩,
  ⟨5637, decodePositions 8 0xde5ab48a568d2ac2e155592a701541b4a82e55, [3, 6]⟩,
  ⟨5646, decodePositions 24 0xbaaed72346e467dc676b71bd6dfeadb425ab6a1cdcc3850c6f3a0dde41baa8374c06e8c0d3311985c330b066158cc291919831ac0614e0b888, [0, 1, 3, 5, 6, 8, 9]⟩,
  ⟨5661, decodePositions 21 0x6178ec2f19858cb0843e0819c0e4d81b4b00215f51fbe2397c006f7e7defc2bdf817b3caee0951530a09bd0a3c19e581a29e, [0, 1, 2, 7, 8, 9]⟩,
  ⟨5682, decodePositions 8 0xb72e76cb96d87ddaa037c1e6f61ede4bd3c509, [0, 1, 8, 9]⟩,
  ⟨5691, decodePositions 8 0xe80a1cfda795f0720a92e17a590849ffd13cfa, [3, 6]⟩,
  ⟨5698, decodePositions 12 0xc1bfb7295edcb35b708b6d1b0b341d5d8b9ae57305ae5fe955de91950, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨5740, decodePositions 8 0xb72fd6d50eda21d8c6b308fa5970c9fc893deb, [0, 1, 8, 9]⟩,
  ⟨5763, (2 ^ 363362) ||| (2 ^ 363546), [8, 9]⟩,
  ⟨5774, decodePositions 6 0x274d5ccb6f7fad6fdd49ef97bd9ce, [8, 9]⟩,
  ⟨5786, (2 ^ 174240) ||| (2 ^ 272751) ||| (2 ^ 333231) ||| (2 ^ 335520), [3, 6]⟩,
  ⟨5813, (2 ^ 82970) ||| (2 ^ 91199) ||| (2 ^ 473536) ||| (2 ^ 473932), [0, 1]⟩,
  ⟨5821, decodePositions 8 0x9cb4b396026454cc5dc76084ea475c635b8c3f, [0, 1, 8, 9]⟩,
  ⟨5833, (2 ^ 137) ||| (2 ^ 10775) ||| (2 ^ 172055) ||| (2 ^ 443657), [2, 7]⟩,
  ⟨5840, decodePositions 12 0xc03ff36eb66dd4cdb31984b3233a61f149b37f18e7e31ce463578b659, [2, 3, 5]⟩,
  ⟨5849, (2 ^ 143777) ||| (2 ^ 151791) ||| (2 ^ 171951) ||| (2 ^ 446177), [2, 7]⟩,
  ⟨5854, decodePositions 16 0xea353cdf879b0cf2e75dd3337f5668a97d1119851decf2bd80c0aef1b5dcfeb74254f979aed9, [3, 4, 7]⟩,
  ⟨5897, (2 ^ 314843) ||| (2 ^ 321412), [8, 9]⟩,
  ⟨5901, (2 ^ 313060) ||| (2 ^ 320675), [8, 9]⟩,
  ⟨5903, (2 ^ 71115) ||| (2 ^ 272715) ||| (2 ^ 291891) ||| (2 ^ 453171), [2, 4]⟩,
  ⟨5904, (2 ^ 71140) ||| (2 ^ 393700), [0]⟩,
  ⟨5924, decodePositions 6 0x26251c9d4f120681e1903b1184ecf, [0, 1]⟩,
  ⟨5976, (2 ^ 111473) ||| (2 ^ 272753), [3, 7]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows6_checked : fifthRows6.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows6_sound : ∀ c, RowSound 5 c (savedLayer fifthRows6 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows6_checked

def fifthRows7 : List RecordedRow := [
  ⟨5996, decodePositions 10 0x3a8c273aa3e5761c4d3d28aaa50ee0ec4613b3c150a829ae, [0, 2, 4, 5, 7]⟩,
  ⟨6031, (2 ^ 111562) ||| (2 ^ 172042) ||| (2 ^ 212362) ||| (2 ^ 393802), [2, 3, 4, 7]⟩,
  ⟨6040, decodePositions 8 0xec151d7613a921f2f639b887336da5cb1ca61b, [2, 7]⟩,
  ⟨6051, decodePositions 10 0x3a909f3ae0e566fc74a2c13957993ac81d54adc1506829b0, [0, 2, 4, 7, 8]⟩,
  ⟨6058, decodePositions 6 0x214eb25156462506cf58150b009e8, [2, 3, 4, 7]⟩,
  ⟨6097, decodePositions 10 0x24bbac96499295324df6454fc79618ec2b19e64149f0280d, [0, 1, 8, 9]⟩,
  ⟨6102, decodePositions 8 0xaf0c75b91ab2135642344bf486b350d53a0431, [3, 6]⟩,
  ⟨6113, (2 ^ 50878) ||| (2 ^ 58342) ||| (2 ^ 60442), [0, 1, 8]⟩,
  ⟨6117, decodePositions 7 0x182f19fc4a3ee7c7c918f69908ad303386, [2, 4, 6, 8, 9]⟩,
  ⟨6128, decodePositions 9 0x751a7e7741cdf8395c5d15b88f070fe029ed5d11600, [0, 3, 4, 7, 8]⟩,
  ⟨6142, decodePositions 16 0xc03fd1cc819c1029aa03fa4c7f484fe8f9fd1d366fc457f83c40878800f0fe1e1e014df024a0, [2, 3, 5]⟩,
  ⟨6158, decodePositions 8 0x9cc39394e6643dcc5937b876f6995ed23bd953, [0, 1, 8, 9]⟩,
  ⟨6177, (2 ^ 333258) ||| (2 ^ 335846), [3]⟩,
  ⟨6179, (2 ^ 285051) ||| (2 ^ 325371) ||| (2 ^ 333258) ||| (2 ^ 446331), [2, 7]⟩,
  ⟨6240, (2 ^ 305) ||| (2 ^ 10560) ||| (2 ^ 393600) ||| (2 ^ 443825), [2, 7]⟩,
  ⟨6245, (2 ^ 312137) ||| (2 ^ 312797) ||| (2 ^ 365361) ||| (2 ^ 373629), [0, 1]⟩,
  ⟨6253, decodePositions 8 0x6783a80481008d9163d0f17c1e2d014fe8289d, [0, 1]⟩,
  ⟨6268, (2 ^ 393638) ||| (2 ^ 446381), [2, 7]⟩,
  ⟨6310, decodePositions 8 0xdd4cb806663a32c2919672caa7d64d7d291599, [2, 4, 5, 7]⟩,
  ⟨6339, decodePositions 8 0xea4ebca6238ddff189db65e5647fec76ed8b5f, [2, 7]⟩,
  ⟨6346, (2 ^ 76661) ||| (2 ^ 111410) ||| (2 ^ 171890) ||| (2 ^ 298421), [2, 3, 4, 7]⟩,
  ⟨6385, (2 ^ 131151) ||| (2 ^ 133664) ||| (2 ^ 433969) ||| (2 ^ 436537), [0, 1]⟩,
  ⟨6390, decodePositions 21 0x70c49e079dc0f3381b070279e04e5bfe837c61ef8b3ddea5bbba776406ec0adbab9b700b6e0060170918e0a7cc01ef802930, [0, 1, 2, 7, 8, 9]⟩,
  ⟨6401, (2 ^ 313646) ||| (2 ^ 322300) ||| (2 ^ 373351) ||| (2 ^ 380923), [8, 9]⟩,
  ⟨6405, decodePositions 9 0x73f77e70af454ba8a95181ac2dc18590a014970292a, [3, 5, 6, 8]⟩,
  ⟨6416, (2 ^ 113822) ||| (2 ^ 333334) ||| (2 ^ 335582) ||| (2 ^ 454294), [3, 6]⟩,
  ⟨6446, (2 ^ 304937) ||| (2 ^ 312545), [0, 1]⟩,
  ⟨6451, decodePositions 6 0x3010c2511849dc24586014ec027a1, [0, 1]⟩,
  ⟨6457, (2 ^ 111) ||| (2 ^ 10514) ||| (2 ^ 443631), [2, 7]⟩,
  ⟨6472, decodePositions 8 0xec31fd712fad7df5aa39cc97393ee64284c505, [0, 1, 8, 9]⟩,
  ⟨6493, (2 ^ 50414) ||| (2 ^ 58014), [8, 9]⟩,
  ⟨6502, decodePositions 6 0x274a5cca6730e165a09cafcb15e2a, [8, 9]⟩,
  ⟨6525, (2 ^ 63042) ||| (2 ^ 143682) ||| (2 ^ 152799) ||| (2 ^ 394719), [3, 6]⟩,
  ⟨6542, decodePositions 14 0x302de5381aa32f91eff1ef5abde887bcf2f7931afcd1880a30eac61ca4c38e9385a, [0, 1, 3, 6, 8, 9]⟩,
  ⟨6547, (2 ^ 89217) ||| (2 ^ 100122) ||| (2 ^ 184513) ||| (2 ^ 193084), [8, 9]⟩,
  ⟨6555, decodePositions 8 0xb6e13641fec76a58baa1c25435248649e0b3f1, [3, 6]⟩,
  ⟨6562, decodePositions 12 0xe1055248a9cc3f3900e71f90e3ef5a0849b7491d35238598709c8e12b, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨6577, (2 ^ 57) ||| (2 ^ 11693) ||| (2 ^ 394733), [3]⟩,
  ⟨6594, (2 ^ 10092) ||| (2 ^ 11573) ||| (2 ^ 292332) ||| (2 ^ 394613), [2, 7]⟩,
  ⟨6600, (2 ^ 147) ||| (2 ^ 11523), [3]⟩,
  ⟨6611, decodePositions 12 0xe1127ae8035ce9eac50d47c761d0ebf6856913ad1c110f4d52119b7e3, [0, 1, 2, 4, 8, 9]⟩,
  ⟨6615, decodePositions 6 0x38881e24c393606d074ceb2191a93, [2, 4, 8]⟩,
  ⟨6620, (2 ^ 143787) ||| (2 ^ 152703), [3]⟩,
  ⟨6647, (2 ^ 72063) ||| (2 ^ 273663) ||| (2 ^ 331790) ||| (2 ^ 334143), [4, 5]⟩,
  ⟨6723, decodePositions 8 0x9c3b73433e63534a00371ea0df3c1bda137819, [3, 6]⟩,
  ⟨6730, decodePositions 12 0xe123781542df84db6ccb6d336da46754bce2279c3b5386dcdb68130db, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨6774, decodePositions 9 0x58806afed75c3cab42dc7b814a900816f4f18c91980, [0, 1, 3, 6, 8]⟩,
  ⟨6789, decodePositions 6 0x3678c9b6c40f8001ef042cae04f81, [0, 1, 2, 4]⟩,
  ⟨6797, decodePositions 8 0xd2541a47b347ea68ae899b3f3149a5d104b96c, [2, 7]⟩,
  ⟨6800, decodePositions 8 0xaf91f5a17eb41c55e261963e32be064e68b350, [4, 5]⟩,
  ⟨6805, decodePositions 6 0x28d30513e6683c046a801730027e6, [2, 3, 4, 7]⟩,
  ⟨6814, (2 ^ 291302) ||| (2 ^ 392102), [3, 5]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows7_checked : fifthRows7.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows7_sound : ∀ c, RowSound 5 c (savedLayer fifthRows7 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows7_checked


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
