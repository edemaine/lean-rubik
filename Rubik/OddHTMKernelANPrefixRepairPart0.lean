module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for repair positions in the AN coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def anPrefixRepairWords0 : List CosetSolutionWord := [
  ⟨(92, 7413, 6), 18, 0x8a140c1224256914582867⟩,
  ⟨(92, 7413, 7), 18, 0xe0435013ac066a48a0ada7⟩,
  ⟨(240, 23032, 1), 18, 0x8d1344d2a9a0410291c0e3⟩,
  ⟨(240, 23032, 4), 18, 0x2534009035606a4274b428⟩,
  ⟨(1032, 14110, 5), 18, 0xc580d0d1208b6a024311ab⟩,
  ⟨(1032, 18541, 0), 18, 0x4d09c470202d3c11021c8b⟩,
  ⟨(1052, 20380, 0), 18, 0x1c2801c03c0c4304d0485ab⟩,
  ⟨(1052, 20380, 1), 18, 0x1c2801c0534c131161405ab⟩,
  ⟨(1052, 20380, 7), 18, 0x1c2801c0535703357044026⟩,
  ⟨(1388, 14823, 5), 18, 0x180809803b5703120169950⟩,
  ⟨(2210, 21292, 3), 18, 0x548545819a7690cd0b544⟩,
  ⟨(2210, 22003, 3), 18, 0x43304e3825aa6912d0b4e4⟩,
  ⟨(2244, 8877, 5), 18, 0x72400a010ca8052d24026⟩,
  ⟨(2244, 8877, 8), 18, 0x72400a011248194d24026⟩,
  ⟨(2244, 33744, 2), 18, 0x1c2801c0340f0220886ac86⟩,
  ⟨(2244, 33744, 4), 18, 0x1c2801c0340f02260822e0b⟩,
]

private theorem anPrefixRepairWords0_checked :
    anPrefixRepairWords0.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords1 : List CosetSolutionWord := [
  ⟨(2244, 33744, 11), 18, 0x1c2801c03414d0a5a809886⟩,
  ⟨(2244, 37968, 8), 18, 0xd21c0702c30486065b570⟩,
  ⟨(2250, 21821, 3), 18, 0x1c2801c0229a82220481110⟩,
  ⟨(2250, 21821, 6), 18, 0xad50d22688e0218862282a⟩,
  ⟨(2250, 21821, 9), 18, 0xe581c066c165389aa14140⟩,
  ⟨(2472, 20571, 2), 18, 0x5585456a5a60c088684c1⟩,
  ⟨(2472, 20571, 3), 18, 0x558543819a45348981201⟩,
  ⟨(2472, 26947, 0), 18, 0x43311436ae0781110234e1⟩,
  ⟨(2852, 25806, 2), 18, 0x1625153019830385644348a⟩,
  ⟨(2852, 25806, 7), 18, 0x1623812d1202482c8681c24⟩,
  ⟨(2985, 38665, 3), 18, 0x4331143685645c101410e4⟩,
  ⟨(2985, 38665, 8), 18, 0x18080982305443057030489⟩,
  ⟨(3636, 33744, 3), 18, 0x5490e5685044416159144⟩,
  ⟨(3636, 33744, 11), 18, 0x1c2801c0440ed4110d4360b⟩,
  ⟨(4320, 8824, 9), 18, 0x87041212180a014e23b40a⟩,
  ⟨(4320, 8824, 10), 18, 0x1425b56142849698870a1aa⟩,
]

private theorem anPrefixRepairWords1_checked :
    anPrefixRepairWords1.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords2 : List CosetSolutionWord := [
  ⟨(4377, 9568, 4), 18, 0xd0a8b0184c48182d240ca⟩,
  ⟨(4377, 9568, 11), 18, 0xd0a8b0184c481d2d24029⟩,
  ⟨(4377, 33049, 11), 18, 0x4d2284a11a084b426684d0⟩,
  ⟨(4377, 38665, 1), 18, 0x18080982411446ada66a089⟩,
  ⟨(4377, 38665, 5), 18, 0x180809824c15021a0b22208⟩,
  ⟨(4377, 38665, 8), 18, 0x180809824c0ed099ab0a489⟩,
  ⟨(4386, 19914, 3), 18, 0x1808098221dab22e0481170⟩,
  ⟨(4386, 19914, 6), 18, 0x143828496c103501a7040e2⟩,
  ⟨(4386, 19914, 9), 18, 0x6d394c0681422248921c27⟩,
  ⟨(4410, 21291, 3), 18, 0x5590e36a607691100b4e1⟩,
  ⟨(4410, 21996, 3), 18, 0x5590e55b4f0225a681c8b⟩,
  ⟨(4608, 25687, 0), 18, 0xc580d0d011418060622dab⟩,
  ⟨(4988, 20572, 3), 18, 0x5590e5819a78052d5120a⟩,
  ⟨(4988, 20572, 4), 18, 0x5590e56a4305060681204⟩,
  ⟨(4988, 20572, 11), 18, 0xe45b6061402d500e5534e5⟩,
  ⟨(4988, 26940, 0), 18, 0x43304e369a043b48869204⟩,
]

private theorem anPrefixRepairWords2_checked :
    anPrefixRepairWords2.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords3 : List CosetSolutionWord := [
  ⟨(5171, 9336, 8), 18, 0x4331143699a8811a68116d⟩,
  ⟨(5171, 39793, 11), 18, 0x5590e36a6076912154027⟩,
  ⟨(5175, 9912, 3), 18, 0x43304e5821aa811015402a⟩,
  ⟨(5175, 34057, 3), 18, 0x54854382da7811613c027⟩,
  ⟨(5191, 9504, 4), 18, 0xc580d0d12606825b058606⟩,
  ⟨(5191, 36356, 0), 18, 0x4d09c470202d5350d09c26⟩,
  ⟨(5191, 36356, 3), 18, 0x43311435860922da8099a6⟩,
  ⟨(5191, 36356, 4), 18, 0xc05090d03487099ab22c90⟩,
  ⟨(5272, 8785, 5), 18, 0x18080980540c4585a481d64⟩,
  ⟨(5455, 39864, 9), 18, 0x6d01c4a0285002c814c144⟩,
  ⟨(5608, 19241, 0), 18, 0x4559602300e92220434141⟩,
  ⟨(5608, 19241, 3), 18, 0x4559602300cd411a74c141⟩,
  ⟨(5608, 19241, 6), 18, 0x4559602300cd4c088534e1⟩,
  ⟨(5608, 34105, 6), 18, 0x140481a881890141243ae04⟩,
  ⟨(5887, 17574, 3), 18, 0xc038d102ac26091b0534c1⟩,
  ⟨(5896, 17575, 3), 17, 0x601c68815613048d829a6⟩,
]

private theorem anPrefixRepairWords3_checked :
    anPrefixRepairWords3.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords4 : List CosetSolutionWord := [
  ⟨(6607, 7608, 11), 18, 0x54854582e07811015408a⟩,
  ⟨(6607, 7614, 0), 17, 0xd544ec5114f0b828189a5⟩,
  ⟨(6607, 7614, 3), 17, 0x2ac2a1b50d5b60b0b510⟩,
  ⟨(6607, 9913, 0), 18, 0x43304e3821aa685643b42a⟩,
  ⟨(6607, 9913, 1), 18, 0x43304e5825a769164690f0⟩,
  ⟨(6607, 9913, 2), 18, 0x43304e5820270b4c4690f0⟩,
  ⟨(6607, 9913, 3), 18, 0x43304e3821a7811613c087⟩,
  ⟨(6607, 9913, 7), 18, 0x43304e3824870c0c43b42a⟩,
  ⟨(6607, 9913, 8), 18, 0x43304e3821aa6856454087⟩,
  ⟨(6607, 9913, 10), 18, 0x4341145821aa68564810ed⟩,
  ⟨(6607, 37399, 0), 18, 0x558545819a7805015348a⟩,
  ⟨(6616, 7609, 8), 18, 0x5490e36a5aa804c45408a⟩,
  ⟨(6616, 7615, 3), 18, 0x55854582e0a685043c08a⟩,
  ⟨(6616, 9336, 0), 18, 0x161534278054d41406281a2⟩,
  ⟨(6616, 9336, 1), 18, 0x43411436ac8a24104804ed⟩,
  ⟨(6616, 9336, 2), 18, 0x43304e5821a45342b0b490⟩,
]

private theorem anPrefixRepairWords4_checked :
    anPrefixRepairWords4.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords5 : List CosetSolutionWord := [
  ⟨(6616, 9336, 7), 18, 0x43304e36ae0a68524684f0⟩,
  ⟨(6616, 9336, 8), 18, 0x1005090a815b04c16d58544⟩,
  ⟨(6616, 9336, 10), 18, 0x43304e36982a23504684f0⟩,
  ⟨(6616, 32262, 8), 18, 0x18080980490d00b4286a206⟩,
  ⟨(6948, 9609, 5), 18, 0xe45160809ca90ac29825a9⟩,
  ⟨(6959, 33892, 6), 17, 0x7118266ac0d82e06240c1⟩,
  ⟨(6988, 39651, 7), 18, 0xf01ac24489a481c6d510e2⟩,
  ⟨(6988, 39651, 9), 18, 0xe0435013ac0b0a02709887⟩,
  ⟨(6993, 8890, 1), 18, 0xe4389a82286881829825a9⟩,
  ⟨(6993, 8890, 4), 18, 0x14450dab22806504ed5c0d0⟩,
  ⟨(8056, 8137, 5), 18, 0x1238156d01a09819b040609⟩,
  ⟨(8056, 26585, 0), 18, 0xd0a80a119a722c8d505a8⟩,
  ⟨(8056, 26585, 3), 18, 0x5490e540606221ab0a5a9⟩,
  ⟨(8056, 26585, 5), 18, 0xd0a80a119a45056181da8⟩,
  ⟨(8075, 30948, 5), 18, 0x43311456ac872416d5120a⟩,
  ⟨(8075, 40083, 4), 18, 0x5490e36a08a2410d39207⟩,
]

private theorem anPrefixRepairWords5_checked :
    anPrefixRepairWords5.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords6 : List CosetSolutionWord := [
  ⟨(8147, 30420, 4), 18, 0xc0501a43a5a55c0276ac28⟩,
  ⟨(8147, 30420, 6), 18, 0xc580d0d034e14c0890c0cd⟩,
  ⟨(8151, 7804, 4), 18, 0x6a0282a1c00b11c70199a8⟩,
  ⟨(8399, 19636, 2), 18, 0x5585450b5304b60923501⟩,
  ⟨(8517, 9529, 8), 18, 0x12438a0a2b5403a60509886⟩,
  ⟨(8767, 8112, 4), 18, 0x1c2801c23c0eb0a0900b4c4⟩,
  ⟨(8795, 7683, 5), 18, 0x234c046135026982653426⟩,
  ⟨(8795, 7683, 9), 18, 0x1238156d13541340860c12d⟩,
  ⟨(8799, 35467, 5), 18, 0xa711c272c048028b02a5ab⟩,
  ⟨(8871, 34444, 5), 18, 0x55854582c2a240d038607⟩,
  ⟨(8871, 35851, 4), 18, 0x43404e382027241305060a⟩,
  ⟨(9148, 7251, 4), 18, 0x5485436a4870c17051207⟩,
  ⟨(9148, 18939, 1), 18, 0x43304e30c0c1591a444164⟩,
  ⟨(10927, 14983, 11), 18, 0x1c2801c2311300b42b6ae09⟩,
  ⟨(10927, 22488, 11), 18, 0x4331145699a7805243c087⟩,
  ⟨(10927, 22494, 3), 18, 0x43404e56ada86c1016ae01⟩,
]

private theorem anPrefixRepairWords6_checked :
    anPrefixRepairWords6.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords7 : List CosetSolutionWord := [
  ⟨(10927, 39793, 0), 18, 0x1643b48a810ed40c49189a0⟩,
  ⟨(10927, 39793, 1), 18, 0x5585456a5ab811a80c0d0⟩,
  ⟨(10927, 39793, 2), 18, 0x5590e56a087241648054d⟩,
  ⟨(10927, 39793, 7), 18, 0x5485456a4272356468550⟩,
  ⟨(10927, 39793, 10), 18, 0x5590e3819a13b4890c02d⟩,
  ⟨(10927, 39793, 11), 18, 0xeb1340b80c2d8202682daa⟩,
  ⟨(10936, 14358, 0), 18, 0x4331143821a7811613c087⟩,
  ⟨(10936, 22489, 8), 18, 0x43304e38220a811613c087⟩,
  ⟨(10936, 22495, 0), 17, 0xd3c48c5054f3b82b281a3⟩,
  ⟨(10936, 22495, 3), 18, 0x5585436ac8b685a86ae04⟩,
  ⟨(10936, 34056, 0), 18, 0x5590e5819aa6910454027⟩,
  ⟨(10936, 34056, 1), 18, 0x5585456a42d511a60c030⟩,
  ⟨(10936, 34056, 2), 18, 0x548543819aa6910469150⟩,
  ⟨(10936, 34056, 3), 18, 0x5590e5819a7805015348a⟩,
  ⟨(10936, 34056, 7), 18, 0x5590e382da7685048114d⟩,
  ⟨(10936, 34056, 10), 18, 0x5590e38188a0c1248114d⟩,
]

private theorem anPrefixRepairWords7_checked :
    anPrefixRepairWords7.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWordsPart0 : List CosetSolutionWord :=
  anPrefixRepairWords0 ++
  anPrefixRepairWords1 ++
  anPrefixRepairWords2 ++
  anPrefixRepairWords3 ++
  anPrefixRepairWords4 ++
  anPrefixRepairWords5 ++
  anPrefixRepairWords6 ++
  anPrefixRepairWords7

theorem anPrefixRepairWordsPart0_checked : anPrefixRepairWordsPart0.all (CosetSolutionWord.check [13, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, anPrefixRepairWordsPart0,
    anPrefixRepairWords0_checked,
    anPrefixRepairWords1_checked,
    anPrefixRepairWords2_checked,
    anPrefixRepairWords3_checked,
    anPrefixRepairWords4_checked,
    anPrefixRepairWords5_checked,
    anPrefixRepairWords6_checked,
    anPrefixRepairWords7_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
