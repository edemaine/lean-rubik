module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for repair positions in the AM coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def amPrefixRepairWords0 : List CosetSolutionWord := [
  ⟨(92, 7413, 6), 18, 0x1013c2c881a45c0eb80524⟩,
  ⟨(92, 7413, 7), 18, 0x1013c2c881a4304ca80524⟩,
  ⟨(240, 23032, 1), 18, 0x1c62ac8b22ca8805b03c143⟩,
  ⟨(240, 23032, 4), 18, 0x221881a62b103801ab8194d⟩,
  ⟨(1032, 14110, 5), 18, 0xc5640671392e0a1413c0e4⟩,
  ⟨(1032, 18541, 0), 18, 0x1c01a0700244b0b4e13402b⟩,
  ⟨(1052, 20380, 0), 18, 0x1a2801c03c0c4304d0485ab⟩,
  ⟨(1052, 20380, 1), 18, 0x1a2801c0534c131161405ab⟩,
  ⟨(1052, 20380, 7), 18, 0x1a2801c0535703357044026⟩,
  ⟨(1388, 14823, 5), 17, 0x809803b5703120169950⟩,
  ⟨(2210, 21292, 3), 17, 0x809805348b0b530584e1⟩,
  ⟨(2210, 22003, 3), 18, 0x1a2801c23b4880b4d040541⟩,
  ⟨(2244, 8877, 5), 18, 0xce22dc2805905b48a81606⟩,
  ⟨(2244, 8877, 8), 18, 0x1c069a066a47028103440a0⟩,
  ⟨(2244, 33744, 2), 18, 0x1a2801c0340f0220886ac86⟩,
  ⟨(2244, 33744, 4), 18, 0x1a2801c0340f02260822e0b⟩,
]

private theorem amPrefixRepairWords0_checked :
    amPrefixRepairWords0.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords1 : List CosetSolutionWord := [
  ⟨(2244, 33744, 11), 18, 0x1a2801c03414d0a5a809886⟩,
  ⟨(2244, 37968, 8), 18, 0x1a93b5640b4234988179571⟩,
  ⟨(2250, 21821, 3), 18, 0x1a2801c0229a82220481110⟩,
  ⟨(2250, 21821, 6), 18, 0xe538d9051540504cd09a0a⟩,
  ⟨(2250, 21821, 9), 18, 0x2e544f12c0d00ae086a830⟩,
  ⟨(2472, 20571, 2), 18, 0x1a2801c2585a16ac286a890⟩,
  ⟨(2472, 20571, 3), 18, 0x1a2801c23348d22da981c90⟩,
  ⟨(2472, 26947, 0), 18, 0x71a06c1b46c540c44050d⟩,
  ⟨(2852, 25806, 2), 18, 0x4d2340c01da622e0624024⟩,
  ⟨(2852, 25806, 7), 18, 0xd390e360c3043524699a1⟩,
  ⟨(2985, 38665, 3), 17, 0x809825c0f05857030489⟩,
  ⟨(2985, 38665, 8), 17, 0x80982305443057030489⟩,
  ⟨(3636, 33744, 3), 18, 0x1a2801c0441504051048486⟩,
  ⟨(3636, 33744, 11), 18, 0x1a2801c0440ed4110d4360b⟩,
  ⟨(4320, 8824, 9), 18, 0xc26952c299a8685613c141⟩,
  ⟨(4320, 8824, 10), 18, 0xc26952c299a9234c13b4e4⟩,
]

private theorem amPrefixRepairWords1_checked :
    amPrefixRepairWords1.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords2 : List CosetSolutionWord := [
  ⟨(4377, 9568, 4), 18, 0x6f0c4ac11a060b606829a4⟩,
  ⟨(4377, 9568, 11), 18, 0x6f0c4ac12c8b2360669da4⟩,
  ⟨(4377, 33049, 11), 17, 0xa335040b4254988188d0f⟩,
  ⟨(4377, 38665, 1), 17, 0x80982411446ada66a089⟩,
  ⟨(4377, 38665, 5), 17, 0x809824c15021a0b22208⟩,
  ⟨(4377, 38665, 8), 17, 0x809824c0ed099ab0a489⟩,
  ⟨(4386, 19914, 3), 17, 0x8098221dab22e0481170⟩,
  ⟨(4386, 19914, 6), 18, 0x10469980534cc22a24729b1⟩,
  ⟨(4386, 19914, 9), 17, 0x6695d019c4e4b96c8a991⟩,
  ⟨(4410, 21291, 3), 18, 0x1c722db0308e1801a169e01⟩,
  ⟨(4410, 21996, 3), 17, 0x614008608e43120b0a424⟩,
  ⟨(4608, 25687, 0), 18, 0xc26952c299a90c0c182130⟩,
  ⟨(4988, 20572, 3), 18, 0x1c65b50d8200a034ed11c6a⟩,
  ⟨(4988, 20572, 4), 18, 0x1ca0a5b040db051202829a7⟩,
  ⟨(4988, 20572, 11), 18, 0x1c65b521224aa2c0f019c47⟩,
  ⟨(4988, 26940, 0), 18, 0x1a2801c022086220896988d⟩,
]

private theorem amPrefixRepairWords2_checked :
    amPrefixRepairWords2.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords3 : List CosetSolutionWord := [
  ⟨(5171, 9336, 8), 18, 0xc28010c02824804d0584eb⟩,
  ⟨(5171, 39793, 11), 18, 0x6a229a060ce96848622da1⟩,
  ⟨(5175, 9912, 3), 17, 0x80982690ed220890a087⟩,
  ⟨(5175, 34057, 3), 18, 0x1a2801c06914d22c860ac8a⟩,
  ⟨(5191, 9504, 4), 18, 0xc5640671392e098243b509⟩,
  ⟨(5191, 36356, 0), 18, 0x1c01a07002446691505b486⟩,
  ⟨(5191, 36356, 3), 18, 0x6c32862688e15944b71587⟩,
  ⟨(5191, 36356, 4), 18, 0x9829c36980c0280923450⟩,
  ⟨(5272, 8785, 5), 17, 0x80980540c4585a481d64⟩,
  ⟨(5455, 39864, 9), 18, 0x1a67282a621c05c0cd80564⟩,
  ⟨(5608, 19241, 0), 18, 0xed13ce0386293b0ee81e01⟩,
  ⟨(5608, 19241, 3), 18, 0x480980c1c0e02a48b81104⟩,
  ⟨(5608, 19241, 6), 18, 0x10138053a42a2a02d305aa⟩,
  ⟨(5608, 34105, 6), 18, 0x1828a02b8a62462dc882487⟩,
  ⟨(5887, 17574, 3), 18, 0x1c9128ab80d014848d81da9⟩,
  ⟨(5896, 17575, 3), 18, 0x1c601c68815613048d829a6⟩,
]

private theorem amPrefixRepairWords3_checked :
    amPrefixRepairWords3.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords4 : List CosetSolutionWord := [
  ⟨(6607, 7608, 11), 17, 0x8098268544310cd59141⟩,
  ⟨(6607, 7614, 0), 17, 0xc544ec5114f0b828189a5⟩,
  ⟨(6607, 7614, 3), 18, 0x22170621505e17850311da3⟩,
  ⟨(6607, 9913, 0), 18, 0xcc38989711a14c0d031150⟩,
  ⟨(6607, 9913, 1), 18, 0x6f0c405809823c030404ed⟩,
  ⟨(6607, 9913, 2), 18, 0x1c129c2782c682209040d01⟩,
  ⟨(6607, 9913, 3), 18, 0x1c62340781c500aca031143⟩,
  ⟨(6607, 9913, 7), 18, 0x1c72c067218861a80a6890d⟩,
  ⟨(6607, 9913, 8), 16, 0x412e4282b1a06c3a991⟩,
  ⟨(6607, 9913, 10), 18, 0xb0a847694ec1248e22981⟩,
  ⟨(6607, 37399, 0), 18, 0x4d2340c03550585248208a⟩,
  ⟨(6616, 7609, 8), 17, 0x80982684e15c0c45c109⟩,
  ⟨(6616, 7615, 3), 18, 0x1a2801c069c88829a682087⟩,
  ⟨(6616, 9336, 0), 18, 0x1c6015a65816d0b564310e3⟩,
  ⟨(6616, 9336, 1), 18, 0x6f385af030ab2242d4348a⟩,
  ⟨(6616, 9336, 2), 17, 0x809804b48d2248609da4⟩,
]

private theorem amPrefixRepairWords4_checked :
    amPrefixRepairWords4.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords5 : List CosetSolutionWord := [
  ⟨(6616, 9336, 7), 18, 0x1c5515a6222023894d2b50d⟩,
  ⟨(6616, 9336, 8), 18, 0x6f385af030a68202d4348a⟩,
  ⟨(6616, 9336, 10), 18, 0x1c68145050147018a0490e5⟩,
  ⟨(6616, 32262, 8), 17, 0x80980490d00b4286a206⟩,
  ⟨(6948, 9609, 5), 18, 0xcc12585615215060622c30⟩,
  ⟨(6959, 33892, 6), 18, 0xeb69d2c11a09091a682429⟩,
  ⟨(6988, 39651, 7), 18, 0x1a90346670d2d5b42b09db0⟩,
  ⟨(6988, 39651, 9), 18, 0xcc12585614262188b09a08⟩,
  ⟨(6993, 8890, 1), 18, 0x1ca2286d591404c14458570⟩,
  ⟨(6993, 8890, 4), 18, 0xa0a9a360db04c1016a5a4⟩,
  ⟨(8056, 8137, 5), 18, 0x12353003799e621da15b545⟩,
  ⟨(8056, 26585, 0), 18, 0x1c22acb0118080b4e44b489⟩,
  ⟨(8056, 26585, 3), 18, 0x60a04c1b5402a08669124⟩,
  ⟨(8056, 26585, 5), 18, 0x2e2ac0e4b94388a276a824⟩,
  ⟨(8075, 30948, 5), 18, 0x1a2801c232a070c10d80530⟩,
  ⟨(8075, 40083, 4), 17, 0x80980310ed099b022150⟩,
]

private theorem amPrefixRepairWords5_checked :
    amPrefixRepairWords5.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords6 : List CosetSolutionWord := [
  ⟨(8147, 30420, 4), 18, 0xa72998b234cc09d2430964⟩,
  ⟨(8147, 30420, 6), 18, 0x1013024414e2315a45848d⟩,
  ⟨(8151, 7804, 4), 18, 0x60a04c01a01510e15b429⟩,
  ⟨(8399, 19636, 2), 18, 0x1a2801c022c9042a0822830⟩,
  ⟨(8517, 9529, 8), 18, 0x1113402c5c4066c12132c24⟩,
  ⟨(8767, 8112, 4), 18, 0x1a2801c23c0eb0a0900b4c4⟩,
  ⟨(8795, 7683, 5), 18, 0xac0b86c01da16c0c15b56d⟩,
  ⟨(8795, 7683, 9), 18, 0x11408cc045ab8182621828⟩,
  ⟨(8799, 35467, 5), 18, 0xac0b86c034303342909c29⟩,
  ⟨(8871, 34444, 5), 17, 0x80982690ca0aa01405ab⟩,
  ⟨(8871, 35851, 4), 18, 0x1a2801c0690d0505a6240ca⟩,
  ⟨(9148, 7251, 4), 17, 0x80980491a869c2441141⟩,
  ⟨(9148, 18939, 1), 18, 0x1c1515443b4a8222046a026⟩,
  ⟨(10927, 14983, 11), 18, 0x1a2801c2311300b42b6ae09⟩,
  ⟨(10927, 22488, 11), 18, 0x1a2801c0684e44912d3282a⟩,
  ⟨(10927, 22494, 3), 17, 0x8098269c2b69e096ac27⟩,
]

private theorem amPrefixRepairWords6_checked :
    amPrefixRepairWords6.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords7 : List CosetSolutionWord := [
  ⟨(10927, 39793, 0), 18, 0x8c129e6699e6090e90c16d⟩,
  ⟨(10927, 39793, 1), 18, 0x1a2801c23348d218890a9a4⟩,
  ⟨(10927, 39793, 2), 18, 0x8c129e6699eb6c16d0a14d⟩,
  ⟨(10927, 39793, 7), 18, 0xd390e360cc16c0c124130⟩,
  ⟨(10927, 39793, 10), 18, 0xa0a9a360cc16c0c124130⟩,
  ⟨(10927, 39793, 11), 18, 0x8c129e6699e60916469d2d⟩,
  ⟨(10936, 14358, 0), 18, 0xcc3898964164412086a827⟩,
  ⟨(10936, 22489, 8), 18, 0x1a2801c0684e44912d410e1⟩,
  ⟨(10936, 22495, 0), 17, 0x8098269144304d059141⟩,
  ⟨(10936, 22495, 3), 17, 0x7711ea71e2a23c8828203⟩,
  ⟨(10936, 34056, 0), 18, 0x1c901ca2534b00986258543⟩,
  ⟨(10936, 34056, 1), 18, 0x1c11a82a820ab22c9059561⟩,
  ⟨(10936, 34056, 2), 18, 0x1ca801cb130902406d02cac⟩,
  ⟨(10936, 34056, 3), 18, 0x1c92344a828100a062490e5⟩,
  ⟨(10936, 34056, 7), 18, 0x6c00cc48262d03600809ea⟩,
  ⟨(10936, 34056, 10), 18, 0xe2288c1304b23606810d0⟩,
]

private theorem amPrefixRepairWords7_checked :
    amPrefixRepairWords7.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWordsPart0 : List CosetSolutionWord :=
  amPrefixRepairWords0 ++
  amPrefixRepairWords1 ++
  amPrefixRepairWords2 ++
  amPrefixRepairWords3 ++
  amPrefixRepairWords4 ++
  amPrefixRepairWords5 ++
  amPrefixRepairWords6 ++
  amPrefixRepairWords7

theorem amPrefixRepairWordsPart0_checked : amPrefixRepairWordsPart0.all (CosetSolutionWord.check [14, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, amPrefixRepairWordsPart0,
    amPrefixRepairWords0_checked,
    amPrefixRepairWords1_checked,
    amPrefixRepairWords2_checked,
    amPrefixRepairWords3_checked,
    amPrefixRepairWords4_checked,
    amPrefixRepairWords5_checked,
    amPrefixRepairWords6_checked,
    amPrefixRepairWords7_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
