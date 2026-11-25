module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase0Group0 : List CosetSolutionWord := [
  ⟨(12, 12476, 10), 20, 0x42caf14045699a721a0709829⟩,
  ⟨(12, 19385, 10), 19, 0x1104809e2684ed490f031206⟩,
  ⟨(12, 27953, 3), 18, 0x20b8206f1b6060a82d8202d⟩,
  ⟨(23, 32751, 4), 19, 0x1104809e2310f04b4300a60a⟩,
  ⟨(163, 32499, 5), 20, 0x309e781c115920a225a9691b0⟩,
  ⟨(183, 31127, 0), 19, 0x2404708c16183031104685a7⟩,
  ⟨(183, 31127, 5), 19, 0x4124309c082027235703048b⟩,
  ⟨(230, 12386, 5), 20, 0x4853030dc3810d022a0b0a086⟩,
  ⟨(230, 14548, 0), 20, 0x5960881a2330490504866c027⟩,
  ⟨(230, 14548, 2), 20, 0x4411058de50c0e45848d21a0a⟩,
  ⟨(230, 14548, 4), 20, 0x2417040de3685246a5a7810c4⟩,
  ⟨(230, 14548, 5), 20, 0x334ea7a4af1850d3360722486⟩,
  ⟨(230, 14548, 6), 20, 0x4852d589c0235445848d21a0a⟩,
  ⟨(230, 14548, 8), 20, 0x309e781c11218903c0c4811a6⟩,
  ⟨(430, 13588, 4), 19, 0x417040de3410f05352123606⟩,
  ⟨(430, 27060, 4), 19, 0x417040de3698245b54d5c087⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group0_checked : depthFiveAPCQIRepairWordsCase0Group0.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group1 : List CosetSolutionWord := [
  ⟨(430, 27060, 9), 19, 0x417040de369824310e134087⟩,
  ⟨(430, 40014, 4), 19, 0x417040de3686098112d825a4⟩,
  ⟨(430, 40014, 8), 20, 0x4411058de53b48d09a07684cd⟩,
  ⟨(430, 40014, 9), 20, 0xb504585503c02a03c6138c49⟩,
  ⟨(711, 12830, 7), 20, 0x4410d309e268561828262202a⟩,
  ⟨(885, 13194, 3), 20, 0x3adc61bd0e2850d0a08869824⟩,
  ⟨(1116, 14349, 2), 20, 0x440c1409e0219446c14d22201⟩,
  ⟨(1382, 15042, 6), 20, 0x4410d309e08202b0a1a80a5a1⟩,
  ⟨(1447, 26050, 4), 19, 0x417040de50b608691a169c2b⟩,
  ⟨(1638, 25665, 0), 18, 0xf033d0289543808ed81c87⟩,
  ⟨(1638, 27274, 6), 20, 0x8a162489eb680ea815a481d41⟩,
  ⟨(2080, 6050, 8), 19, 0x417040de58114d586080a609⟩,
  ⟨(2900, 23436, 0), 20, 0x42cac0b9e3591a4535043410d⟩,
  ⟨(2900, 23436, 4), 19, 0x22086984f11141821aa0a48b⟩,
  ⟨(2999, 14590, 1), 20, 0x43d038ade50b6078182449104⟩,
  ⟨(2999, 14590, 6), 20, 0x43d038ade50b60a6adb041104⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group1_checked : depthFiveAPCQIRepairWordsCase0Group1.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group2 : List CosetSolutionWord := [
  ⟨(2999, 14590, 7), 20, 0x415e388a007850d234f04c026⟩,
  ⟨(2999, 14590, 8), 20, 0xada9834280a82b1bca6684c4⟩,
  ⟨(2999, 14605, 0), 19, 0x417040de54850d5855022027⟩,
  ⟨(2999, 23522, 10), 19, 0x417040de50b6088110923608⟩,
  ⟨(3056, 29999, 1), 20, 0x5960881a25306070a48d5c02d⟩,
  ⟨(3056, 29999, 10), 20, 0x82e081bc254848d436016a606⟩,
  ⟨(3070, 29998, 4), 20, 0x42cac0b9e5312070c1244b429⟩,
  ⟨(3084, 25832, 8), 19, 0x402d581e0384d05848a82e06⟩,
  ⟨(3084, 27267, 5), 19, 0x417040de581c2d4c12458550⟩,
  ⟨(3095, 24657, 2), 19, 0x417040de3698282402b6ae0b⟩,
  ⟨(3095, 24657, 8), 19, 0x417040de36ae08692066ae0b⟩,
  ⟨(3309, 23749, 5), 19, 0x417040de509db0304cb240e1⟩,
  ⟨(3309, 23749, 6), 19, 0x417040de509db0484ed21daa⟩,
  ⟨(3309, 29944, 4), 18, 0xe581600391a71bc688a050⟩,
  ⟨(3309, 29944, 8), 20, 0x440c1409e2304875c124584f0⟩,
  ⟨(3309, 29944, 9), 19, 0x1104595e35c0cd4060880488⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group2_checked : depthFiveAPCQIRepairWordsCase0Group2.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group3 : List CosetSolutionWord := [
  ⟨(3633, 12416, 6), 20, 0x32c87801e0310ed821a980521⟩,
  ⟨(3636, 8379, 4), 19, 0x417040de3586013b4c453427⟩,
  ⟨(3636, 11855, 11), 20, 0x43d038ade30b56d8053054026⟩,
  ⟨(3647, 37791, 0), 20, 0x43d038ade30b4c1234cd39164⟩,
  ⟨(3780, 21696, 2), 20, 0x5052d501c0220304b50454026⟩,
  ⟨(3783, 4956, 9), 20, 0x440c1409e2534d0484903b601⟩,
  ⟨(3783, 21036, 4), 19, 0x4124309c221e096aa015c029⟩,
  ⟨(4137, 16772, 11), 20, 0x42cac239e533427691213c161⟩,
  ⟨(4211, 16227, 5), 19, 0x1104809e23120b6a48982829⟩,
  ⟨(4212, 20272, 1), 19, 0x402b681e0811613c10d090cd⟩,
  ⟨(4212, 20272, 3), 19, 0x402b681e0810cd5112d090cd⟩,
  ⟨(4212, 20272, 5), 19, 0x402b681e0811013b56d090cd⟩,
  ⟨(4212, 20272, 7), 20, 0x440c1409e069c866ada122604⟩,
  ⟨(4212, 20272, 11), 19, 0x402b681e0811013b4c46c16d⟩,
  ⟨(4215, 22318, 5), 20, 0x309e781c11690c13c1300b48a⟩,
  ⟨(4391, 23476, 3), 19, 0x417040de551144335212360a⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group3_checked : depthFiveAPCQIRepairWordsCase0Group3.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group4 : List CosetSolutionWord := [
  ⟨(4391, 23476, 4), 19, 0x22060a04f0356d090c169c2b⟩,
  ⟨(4391, 23476, 10), 19, 0x22060a04f11e0a0b50d4c028⟩,
  ⟨(4519, 29998, 4), 19, 0x1e090ac280988d0bc4988962⟩,
  ⟨(4542, 21772, 11), 19, 0x402b681e28188969da1404c4⟩,
  ⟨(4557, 18155, 1), 20, 0x309e781c11311616ada85060b⟩,
  ⟨(4744, 8628, 4), 20, 0x440513a9a5690c14c0c444161⟩,
  ⟨(4806, 24963, 2), 19, 0x1104809e28050d440c44050d⟩,
  ⟨(5164, 16661, 1), 20, 0x440c1409e03c0e12412149208⟩,
  ⟨(5164, 16661, 4), 20, 0x440c1409e03c0e12412143489⟩,
  ⟨(5164, 16661, 7), 19, 0x22060a04f0356d090c16a886⟩,
  ⟨(5164, 16661, 11), 19, 0x417040de5385413410123607⟩,
  ⟨(5164, 31130, 2), 20, 0x8a0081184f090e16adab6a207⟩,
  ⟨(5164, 31130, 11), 20, 0x8a0081184f0c0266a0286a9aa⟩,
  ⟨(5169, 27045, 7), 18, 0x88809e2404c1491a682e0a⟩,
  ⟨(5169, 30191, 3), 20, 0x440c1409e26a08d3b60623524⟩,
  ⟨(5169, 40036, 1), 20, 0x82c2d30608834cd13c80484c4⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group4_checked : depthFiveAPCQIRepairWordsCase0Group4.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group5 : List CosetSolutionWord := [
  ⟨(5283, 2225, 4), 19, 0x417040de38214181a080c141⟩,
  ⟨(5283, 5106, 4), 20, 0x32c87801e0425a43060482c26⟩,
  ⟨(5384, 3960, 1), 19, 0x402b681e081101540c16c0c1⟩,
  ⟨(5384, 3960, 5), 19, 0x402b681e0810cd5112d09161⟩,
  ⟨(5384, 3960, 7), 20, 0x440c1409e069c8b099a12208d⟩,
  ⟨(5384, 3960, 8), 20, 0x440c1409e069c866ada12208d⟩,
  ⟨(5384, 3960, 9), 20, 0x4411058de53c1013110441209⟩,
  ⟨(5384, 3960, 11), 20, 0x4411058de53c1015b52441209⟩,
  ⟨(5643, 9289, 1), 19, 0x4124309c2229a821c9034028⟩,
  ⟨(5643, 9289, 4), 19, 0x4124309c221e080a89059209⟩,
  ⟨(5650, 27074, 4), 20, 0x4410d309e26c101304f034026⟩,
  ⟨(6057, 7517, 5), 19, 0x184f3c0e0890ca21c8d404e1⟩,
  ⟨(6057, 8386, 1), 19, 0x417040de36ae01534e15b42a⟩,
  ⟨(6057, 8386, 5), 19, 0x417040de36982d819704b42a⟩,
  ⟨(6099, 539, 2), 20, 0x4404f29c034356d410c4825ab⟩,
  ⟨(6106, 5320, 5), 20, 0x3a21788cc2189044088099a9⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group5_checked : depthFiveAPCQIRepairWordsCase0Group5.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group6 : List CosetSolutionWord := [
  ⟨(6387, 4987, 2), 20, 0x9964515c5440290920a0ae07⟩,
  ⟨(6818, 24735, 4), 18, 0x20b8206f186085110169c24⟩,
  ⟨(6818, 24735, 7), 19, 0x417040de3325a13352169c24⟩,
  ⟨(6862, 5500, 5), 19, 0x184f3c0e08a8262414d59150⟩,
  ⟨(6862, 5500, 11), 20, 0x309e781c11390c169da981c27⟩,
  ⟨(7086, 4491, 5), 20, 0x43d038ade33ac904b4c121890⟩,
  ⟨(7086, 17371, 6), 19, 0x402d581e23112d310f033430⟩,
  ⟨(7086, 25274, 5), 20, 0x4410d309e22202a0982d404c4⟩,
  ⟨(7101, 29437, 1), 20, 0x4404f1a803485046a9a9825aa⟩,
  ⟨(7101, 33067, 0), 19, 0x208b695e3304ed4060880487⟩,
  ⟨(7101, 33067, 5), 19, 0x208b695e35c144434296848a⟩,
  ⟨(7101, 33067, 7), 19, 0x208b695e3304ed4b4296848a⟩,
  ⟨(7205, 19047, 5), 20, 0x8ae204bd20435643348a6852d⟩,
  ⟨(7205, 19047, 7), 20, 0x43d038ade3391645402d48550⟩,
  ⟨(7205, 32759, 4), 20, 0x43d038ade551121821a16c0e4⟩,
  ⟨(7213, 19220, 5), 20, 0x440c1409e26c0303a5a90c090⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group6_checked : depthFiveAPCQIRepairWordsCase0Group6.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group7 : List CosetSolutionWord := [
  ⟨(7396, 1492, 0), 19, 0x1104809e2441415b4300a087⟩,
  ⟨(7401, 26126, 4), 20, 0x309e781c0f584d0385a1819ab⟩,
  ⟨(7401, 36151, 4), 19, 0x21e81c56f185a68202a821a4⟩,
  ⟨(7610, 38622, 9), 20, 0x309e781c113410d8242b81c8d⟩,
  ⟨(7893, 8569, 6), 20, 0x42caf11c43485248288882604⟩,
  ⟨(7899, 4150, 0), 20, 0x5960881a2333424491b042424⟩,
  ⟨(7899, 4150, 1), 20, 0x5960881a233342430550090e4⟩,
  ⟨(7899, 4150, 3), 20, 0x309e781c1122da4504d00c086⟩,
  ⟨(7899, 4150, 4), 20, 0x4411058de50c0e4336048182a⟩,
  ⟨(7899, 4150, 5), 20, 0x5960881a233a48d8260121c24⟩,
  ⟨(7899, 4150, 6), 20, 0x5960881a23585b03ae0121c24⟩,
  ⟨(7899, 4150, 7), 20, 0x5960881a23585b0405b032c24⟩,
  ⟨(7899, 9750, 10), 19, 0x402b681e23060b221a90c0e4⟩,
  ⟨(8148, 27314, 5), 20, 0x309e781c0f6a08b221ab225a8⟩,
  ⟨(8582, 14785, 5), 20, 0x5960881a256850181a0809c28⟩,
  ⟨(8595, 27953, 6), 19, 0x402d581e2390c46a2060b606⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group7_checked : depthFiveAPCQIRepairWordsCase0Group7.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Part0 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase0Group0 ++
  depthFiveAPCQIRepairWordsCase0Group1 ++
  depthFiveAPCQIRepairWordsCase0Group2 ++
  depthFiveAPCQIRepairWordsCase0Group3 ++
  depthFiveAPCQIRepairWordsCase0Group4 ++
  depthFiveAPCQIRepairWordsCase0Group5 ++
  depthFiveAPCQIRepairWordsCase0Group6 ++
  depthFiveAPCQIRepairWordsCase0Group7

theorem depthFiveAPCQIRepairWordsCase0Part0_checked : depthFiveAPCQIRepairWordsCase0Part0.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase0Part0,
    depthFiveAPCQIRepairWordsCase0Group0_checked,
    depthFiveAPCQIRepairWordsCase0Group1_checked,
    depthFiveAPCQIRepairWordsCase0Group2_checked,
    depthFiveAPCQIRepairWordsCase0Group3_checked,
    depthFiveAPCQIRepairWordsCase0Group4_checked,
    depthFiveAPCQIRepairWordsCase0Group5_checked,
    depthFiveAPCQIRepairWordsCase0Group6_checked,
    depthFiveAPCQIRepairWordsCase0Group7_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
