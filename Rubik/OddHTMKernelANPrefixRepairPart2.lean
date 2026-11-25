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

def anPrefixRepairWords16 : List CosetSolutionWord := [
  ⟨(17540, 9524, 9), 18, 0xe15160b2280609c8d5c164⟩,
  ⟨(17540, 9524, 10), 18, 0x10038cd02a204541245b48a⟩,
  ⟨(17570, 4515, 2), 18, 0x5590e36a0272412d505a7⟩,
  ⟨(17570, 4516, 1), 18, 0x5585456a4872352d3860a⟩,
  ⟨(17570, 8748, 1), 18, 0x43311456988a234cd50607⟩,
  ⟨(17570, 8755, 2), 18, 0x43304e36ac2a240cd385aa⟩,
  ⟨(17570, 26194, 0), 18, 0x548543819a7690cd0b544⟩,
  ⟨(17570, 26194, 11), 18, 0x5590e382da7810cd0b4e1⟩,
  ⟨(17570, 26951, 0), 18, 0x43304e5825aa6912d0b4e4⟩,
  ⟨(17570, 26951, 8), 18, 0x43304e3821a76853051207⟩,
  ⟨(17594, 2726, 5), 17, 0xb11c09688d03b5043060a⟩,
  ⟨(17594, 2726, 6), 18, 0x1623812d11a0769941311a7⟩,
  ⟨(17594, 2726, 7), 17, 0xb11c09688d05412d591a7⟩,
  ⟨(17594, 7699, 0), 18, 0x1238156d13601334ca82024⟩,
  ⟨(17594, 7699, 2), 18, 0x1212b4a88092d310c169201⟩,
  ⟨(17594, 7699, 5), 18, 0x1238156d136015852d32824⟩,
]

private theorem anPrefixRepairWords16_checked :
    anPrefixRepairWords16.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords17 : List CosetSolutionWord := [
  ⟨(17594, 7699, 10), 18, 0x1238156d136013a48982024⟩,
  ⟨(17596, 22729, 0), 18, 0x5590e30ac8d3b52158521⟩,
  ⟨(17596, 22729, 2), 18, 0x5590e30ac8d3b52133501⟩,
  ⟨(17596, 22729, 3), 18, 0x180809806a0266c14182207⟩,
  ⟨(17596, 22729, 5), 18, 0x180809806a5a6090f022607⟩,
  ⟨(17596, 22729, 6), 18, 0x434114334089219ab80544⟩,
  ⟨(17596, 22729, 8), 18, 0x5590e309a045053030521⟩,
  ⟨(17596, 22729, 9), 18, 0x5590e309a043910158521⟩,
  ⟨(17596, 26214, 6), 18, 0x180809806a5a8684cd81e07⟩,
  ⟨(17596, 26214, 10), 18, 0x1808098069d7044088829b0⟩,
  ⟨(17596, 26214, 11), 18, 0x180809806a026511a9829b0⟩,
  ⟨(17596, 39174, 2), 18, 0x5590e344026804cd5b544⟩,
  ⟨(17596, 39174, 5), 18, 0x5590e3440268056133544⟩,
  ⟨(17596, 39174, 7), 18, 0x4331143310f0341046a08d⟩,
  ⟨(17604, 4413, 3), 18, 0x122514e968901591a46ae04⟩,
  ⟨(17604, 4413, 5), 18, 0xb0234e33892d0a090234d0⟩,
]

private theorem anPrefixRepairWords17_checked :
    anPrefixRepairWords17.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords18 : List CosetSolutionWord := [
  ⟨(17604, 4413, 8), 17, 0x3405091ac686960a81c26⟩,
  ⟨(17604, 4413, 10), 18, 0x16d4c1a03c06d0a00b31160⟩,
  ⟨(17604, 13796, 9), 18, 0x3315a25892d4048d3c16d⟩,
  ⟨(17604, 13796, 10), 18, 0x4548da0401613a42a0b609⟩,
  ⟨(17604, 13796, 11), 18, 0x4a0b404388c169c2b6a1a1⟩,
  ⟨(17610, 35451, 5), 18, 0x18080982541244412459208⟩,
  ⟨(17610, 35451, 9), 18, 0x18080980591a60920669a06⟩,
  ⟨(17610, 39658, 0), 18, 0x45595a358c2a0ae014402b⟩,
  ⟨(17610, 39658, 1), 18, 0x45595a358c276ae066850d⟩,
  ⟨(17610, 39658, 5), 18, 0x71c0c1224e0504a72aa05⟩,
  ⟨(17610, 39658, 6), 18, 0x45595a358c272189041206⟩,
  ⟨(17610, 39658, 8), 18, 0xf050d01224a71340a14047⟩,
  ⟨(17610, 39658, 11), 18, 0x45595a358c2a818860c12d⟩,
  ⟨(17615, 29440, 0), 18, 0x4d2286d2ac30486084c164⟩,
  ⟨(17615, 29440, 3), 18, 0x1808098240510405a131110⟩,
  ⟨(17615, 29440, 8), 18, 0x18080982405104b48d59110⟩,
]

private theorem anPrefixRepairWords18_checked :
    anPrefixRepairWords18.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords19 : List CosetSolutionWord := [
  ⟨(17615, 29440, 9), 18, 0x18080982405214348d59110⟩,
  ⟨(17615, 29440, 10), 18, 0xc05090d02c8a0c02869164⟩,
  ⟨(17615, 33472, 0), 17, 0x8502034c00622824334c1⟩,
  ⟨(17615, 33472, 9), 17, 0x8502034c00621c2459161⟩,
  ⟨(17856, 22413, 8), 18, 0x43304e3821aa6856454089⟩,
  ⟨(18465, 20536, 0), 18, 0x43411455b5644b486690e4⟩,
  ⟨(18465, 20536, 4), 18, 0x4a0b46d29d2d099414c024⟩,
  ⟨(18465, 20536, 8), 18, 0x43304e5411013060869144⟩,
  ⟨(18465, 20536, 9), 18, 0x43304e54c124311a8804e4⟩,
  ⟨(18465, 20536, 10), 18, 0xd0a8b01a024810c44b60a⟩,
  ⟨(18465, 20536, 11), 18, 0x43304e54c1245b429804e4⟩,
  ⟨(18465, 26901, 2), 18, 0x43304e5584905c1100a08a⟩,
  ⟨(18465, 26901, 8), 18, 0xd21c07019a13ae065048d⟩,
  ⟨(18465, 28365, 0), 18, 0x7240b02c10d0a8245c101⟩,
  ⟨(18465, 28365, 6), 18, 0x7240b02c0c121da441121⟩,
  ⟨(18465, 34864, 1), 18, 0x548545691104c0cd304e4⟩,
]

private theorem anPrefixRepairWords19_checked :
    anPrefixRepairWords19.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords20 : List CosetSolutionWord := [
  ⟨(18465, 34864, 9), 18, 0x5590e5485a60b56d5b4e4⟩,
  ⟨(18465, 34864, 10), 18, 0x43405b050961820260a48a⟩,
  ⟨(18468, 10814, 0), 18, 0x4a0b46d298276a9a86852d⟩,
  ⟨(18468, 15250, 1), 18, 0x8723504388d051161585ab⟩,
  ⟨(18468, 15250, 3), 18, 0x6c23ce43b944815ee3c44e⟩,
  ⟨(18468, 15250, 6), 18, 0x8723504389013c1105c026⟩,
  ⟨(18468, 15250, 8), 18, 0x8723504388d0384d0305ab⟩,
  ⟨(18479, 1575, 3), 18, 0x187114ee00dca1b42d1a8a7⟩,
  ⟨(19228, 16568, 3), 18, 0x1ca00d4c115872b42d29c6a⟩,
  ⟨(19233, 10823, 2), 18, 0x870c161381043b51044029⟩,
  ⟨(19233, 10823, 3), 18, 0xb03918a22a2a78a2c3bc0c⟩,
  ⟨(19233, 10823, 9), 18, 0x870c161381615417044029⟩,
  ⟨(19233, 10823, 11), 18, 0x870c16138161540c1405a8⟩,
  ⟨(19233, 15249, 0), 18, 0x70b4ad1ada65b426684cd⟩,
  ⟨(19236, 20541, 0), 18, 0x5590e3435043348969144⟩,
  ⟨(19236, 20541, 5), 18, 0xc580d0d01a045b60981828⟩,
]

private theorem anPrefixRepairWords20_checked :
    anPrefixRepairWords20.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords21 : List CosetSolutionWord := [
  ⟨(19236, 20541, 6), 18, 0x5590e343504585a8804e4⟩,
  ⟨(19236, 20541, 7), 17, 0x62c068680f02356d09888⟩,
  ⟨(19236, 20541, 8), 18, 0x548543340c44342680544⟩,
  ⟨(19236, 20541, 11), 18, 0x5590e3491215920869144⟩,
  ⟨(19236, 26896, 1), 18, 0x54854340490441700ac87⟩,
  ⟨(19236, 26896, 11), 18, 0x53a42a1a1a43917041164⟩,
  ⟨(19236, 27957, 2), 18, 0x5490e333428685104b4e4⟩,
  ⟨(19236, 27957, 6), 18, 0x5490e34348b0a02b21db0⟩,
  ⟨(19236, 27957, 7), 18, 0x5585b038101819a96ac87⟩,
  ⟨(19236, 28360, 0), 18, 0x4a240701c16d09c2444161⟩,
  ⟨(19236, 28360, 9), 18, 0x4a240701c121229a4590c1⟩,
  ⟨(19508, 22692, 1), 18, 0x43404e3699a8811a668521⟩,
  ⟨(19508, 22692, 3), 18, 0x43304e36ae0781110234e1⟩,
  ⟨(19508, 26188, 0), 18, 0x5585456a60a6916d240e4⟩,
  ⟨(19746, 20641, 1), 18, 0x238010280e02485aa225a4⟩,
  ⟨(19746, 20641, 2), 18, 0x1c90346670d015860b82824⟩,
]

private theorem anPrefixRepairWords21_checked :
    anPrefixRepairWords21.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords22 : List CosetSolutionWord := [
  ⟨(19746, 20641, 4), 18, 0xe0435013ac066a1a769a07⟩,
  ⟨(19746, 20641, 6), 18, 0x8a140c122425691458286a⟩,
  ⟨(19746, 20641, 9), 18, 0xeb1a80b680e16a1a880521⟩,
  ⟨(20040, 8801, 0), 18, 0x1238156d11144691a90a208⟩,
  ⟨(20040, 8801, 3), 18, 0x1808098224144818896a030⟩,
  ⟨(20040, 8801, 7), 18, 0x1808098224144818880a430⟩,
  ⟨(20040, 8801, 10), 18, 0x8a1410122c446854282807⟩,
  ⟨(20090, 30412, 0), 18, 0xc580d0d036014b4e982c24⟩,
  ⟨(20090, 30412, 1), 18, 0xc11b46b800cd4912169201⟩,
  ⟨(20090, 30412, 4), 18, 0xc580d0d03601404cd3a424⟩,
  ⟨(20090, 30412, 7), 18, 0xc580d0d036013288682c24⟩,
  ⟨(20090, 33897, 4), 18, 0xc05090d121a1484cb23489⟩,
  ⟨(20090, 33897, 9), 18, 0xc05090d119502248a81208⟩,
  ⟨(20090, 33897, 10), 18, 0xc05090d11d618260723489⟩,
  ⟨(20092, 30045, 0), 18, 0xed408e0301aa099a924104⟩,
  ⟨(20092, 30045, 6), 17, 0x758a053404b090e431101⟩,
]

private theorem anPrefixRepairWords22_checked :
    anPrefixRepairWords22.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords23 : List CosetSolutionWord := [
  ⟨(20092, 38493, 0), 18, 0xd21cad1a030306065c104⟩,
  ⟨(20092, 38493, 3), 18, 0x1c2801c058570585a149170⟩,
  ⟨(20092, 38493, 6), 18, 0x1c2801c0584c15b48d41170⟩,
  ⟨(20092, 38493, 7), 17, 0x690e568d2d099a154104⟩,
  ⟨(20092, 38493, 11), 18, 0x1c2801c0585703348d41170⟩,
  ⟨(20097, 3712, 3), 18, 0xc038cca68161411a46a204⟩,
  ⟨(20097, 3712, 4), 18, 0x7023545500cd0ac9023530⟩,
  ⟨(20097, 3712, 7), 18, 0x10d341a2540ad0ac4941102⟩,
  ⟨(20097, 3712, 11), 18, 0x68481a2434ed00e0482447⟩,
  ⟨(20097, 14489, 6), 18, 0x3315a2588eb825b009c86⟩,
  ⟨(20097, 14489, 7), 18, 0x3315a258901328270b606⟩,
  ⟨(20097, 14489, 8), 18, 0x70b444501216a8286ada1⟩,
  ⟨(20106, 2879, 0), 18, 0x340da5414270a2015c028⟩,
  ⟨(20106, 2879, 2), 18, 0x340da54142a6a2096856d⟩,
  ⟨(20106, 2879, 4), 18, 0x4a2c121219423846a19e03⟩,
  ⟨(20106, 2879, 8), 18, 0x340da541427824890c0cd⟩,
]

private theorem anPrefixRepairWords23_checked :
    anPrefixRepairWords23.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWordsPart2 : List CosetSolutionWord :=
  anPrefixRepairWords16 ++
  anPrefixRepairWords17 ++
  anPrefixRepairWords18 ++
  anPrefixRepairWords19 ++
  anPrefixRepairWords20 ++
  anPrefixRepairWords21 ++
  anPrefixRepairWords22 ++
  anPrefixRepairWords23

theorem anPrefixRepairWordsPart2_checked : anPrefixRepairWordsPart2.all (CosetSolutionWord.check [13, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, anPrefixRepairWordsPart2,
    anPrefixRepairWords16_checked,
    anPrefixRepairWords17_checked,
    anPrefixRepairWords18_checked,
    anPrefixRepairWords19_checked,
    anPrefixRepairWords20_checked,
    anPrefixRepairWords21_checked,
    anPrefixRepairWords22_checked,
    anPrefixRepairWords23_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
