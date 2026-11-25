module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase2Group0 : List CosetSolutionWord := [
  ⟨(12, 12476, 10), 20, 0x32caf14045699a721a0709829⟩,
  ⟨(12, 19385, 10), 20, 0x39104809e2684ed490f031206⟩,
  ⟨(12, 27953, 3), 19, 0x34e143486099a823920708ed⟩,
  ⟨(23, 32751, 4), 20, 0x39104809e2310f04b4300a60a⟩,
  ⟨(163, 32499, 5), 20, 0x409e781c115920a225a9691b0⟩,
  ⟨(183, 31127, 0), 20, 0x21886809e2504c4335046ac8d⟩,
  ⟨(183, 31127, 5), 20, 0x3c124309c082027235703048b⟩,
  ⟨(230, 12386, 5), 20, 0x5910158dc3811646a8860a60b⟩,
  ⟨(230, 14548, 0), 20, 0x312086984f141016860a0ae04⟩,
  ⟨(230, 14548, 2), 20, 0x3411058de50c0e45848d21a0a⟩,
  ⟨(230, 14548, 4), 20, 0x34520581c672daa821b0234c4⟩,
  ⟨(230, 14548, 5), 20, 0x315e588a00791303c028091b0⟩,
  ⟨(230, 14548, 6), 20, 0x434ea7a4af1850d5848a8260b⟩,
  ⟨(230, 14548, 8), 20, 0x409e781c11218903c0c4811a6⟩,
  ⟨(430, 13588, 4), 20, 0x3410d309e23b4e45920a6a5a1⟩,
  ⟨(430, 27060, 4), 20, 0x340c1409e0824882342622490⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group0_checked : depthFiveAPCQIRepairWordsCase2Group0.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group1 : List CosetSolutionWord := [
  ⟨(430, 27060, 9), 20, 0x340c1409e23b4c122c8d4b524⟩,
  ⟨(430, 40014, 4), 20, 0x33d038ade3390d0505a44b4e4⟩,
  ⟨(430, 40014, 8), 20, 0x3411058de53b48d09a07684cd⟩,
  ⟨(430, 40014, 9), 20, 0x3b56d23429404c12b8a1685ab⟩,
  ⟨(711, 12830, 7), 20, 0x3410d309e268561828262202a⟩,
  ⟨(885, 13194, 3), 19, 0x2dc61bd0e2850d0a08869824⟩,
  ⟨(1116, 14349, 2), 20, 0x340c1409e0219446c14d22201⟩,
  ⟨(1382, 15042, 6), 20, 0x3410d309e08202b0a1a80a5a1⟩,
  ⟨(1447, 26050, 4), 20, 0x3c17040de50b608691a169c2b⟩,
  ⟨(1638, 25665, 0), 17, 0x1033d0289543808ed81c87⟩,
  ⟨(1638, 27274, 6), 19, 0x19c76116578d01821246ada6⟩,
  ⟨(2080, 6050, 8), 20, 0x3c17040de58114d586080a609⟩,
  ⟨(2900, 23436, 0), 20, 0x32cac0b9e3591a4535043410d⟩,
  ⟨(2900, 23436, 4), 19, 0x1a086984f11141821aa0a48b⟩,
  ⟨(2999, 14590, 1), 20, 0x33d038ade50b6078182449104⟩,
  ⟨(2999, 14590, 6), 20, 0x33d038ade50b60a6adb041104⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group1_checked : depthFiveAPCQIRepairWordsCase2Group1.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group2 : List CosetSolutionWord := [
  ⟨(2999, 14590, 7), 20, 0x21c86809e0218888110d33486⟩,
  ⟨(2999, 14590, 8), 20, 0x21c86809e022da98110d33486⟩,
  ⟨(2999, 14605, 0), 19, 0x11046ada14916d53c0e1448a⟩,
  ⟨(2999, 23522, 10), 20, 0x32caf140456a2060a1a60a02b⟩,
  ⟨(3056, 29999, 1), 20, 0x21c86809e2492078195048604⟩,
  ⟨(3056, 29999, 10), 20, 0x21c86809e2492065910140604⟩,
  ⟨(3070, 29998, 4), 20, 0x32cac0b9e5312070c1244b429⟩,
  ⟨(3084, 25832, 8), 19, 0x116d395e5684c1491a76a029⟩,
  ⟨(3084, 27267, 5), 19, 0x1201481e23288d4c0d03c089⟩,
  ⟨(3095, 24657, 2), 19, 0x260a44090234d038dc333486⟩,
  ⟨(3095, 24657, 8), 19, 0x2e096ac8b240cd395e35b428⟩,
  ⟨(3309, 23749, 5), 20, 0x3410d309e0385a7091013c0cd⟩,
  ⟨(3309, 23749, 6), 19, 0x414239047681426984962410⟩,
  ⟨(3309, 29944, 4), 17, 0x581600391a71bc688a050⟩,
  ⟨(3309, 29944, 8), 20, 0x340c1409e2304875c124584f0⟩,
  ⟨(3309, 29944, 9), 20, 0x340c1409e2304880a08969c8a⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group2_checked : depthFiveAPCQIRepairWordsCase2Group2.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group3 : List CosetSolutionWord := [
  ⟨(3633, 12416, 6), 18, 0xcd5b8af1b0c13c12d5c026⟩,
  ⟨(3636, 8379, 4), 19, 0x412d22c898188d315e54b42a⟩,
  ⟨(3636, 11855, 11), 20, 0x33d038ade30b56d8053054026⟩,
  ⟨(3647, 37791, 0), 20, 0x33d038ade30b4c1234cd39164⟩,
  ⟨(3780, 21696, 2), 20, 0x22086595e50a604441013c026⟩,
  ⟨(3783, 4956, 9), 20, 0x340c1409e2534d0484903b601⟩,
  ⟨(3783, 21036, 4), 20, 0x3410d309e23c150218280b607⟩,
  ⟨(4137, 16772, 11), 19, 0x5444120a8182a695e338564⟩,
  ⟨(4211, 16227, 5), 20, 0x3404f2a845334cd4056d22427⟩,
  ⟨(4212, 20272, 1), 20, 0x3411058de53c12d34110485a8⟩,
  ⟨(4212, 20272, 3), 20, 0x3411058de53c1013113044029⟩,
  ⟨(4212, 20272, 5), 20, 0x3c02b681e0811013b56d090cd⟩,
  ⟨(4212, 20272, 7), 20, 0x340c1409e069c866ada122604⟩,
  ⟨(4212, 20272, 11), 20, 0x3c02b681e0811013b4c46c16d⟩,
  ⟨(4215, 22318, 5), 20, 0x32caf04003698880b4f04c130⟩,
  ⟨(4391, 23476, 3), 19, 0x1a060a04f0352d090f05c028⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group3_checked : depthFiveAPCQIRepairWordsCase2Group3.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group4 : List CosetSolutionWord := [
  ⟨(4391, 23476, 4), 19, 0x1a060a04f0356d090c169c2b⟩,
  ⟨(4391, 23476, 10), 19, 0x1a060a04f11e0a0b50d4c028⟩,
  ⟨(4519, 29998, 4), 18, 0x2090ac280988d0bc4988962⟩,
  ⟨(4542, 21772, 11), 20, 0x3c02b681e28188969da1404c4⟩,
  ⟨(4557, 18155, 1), 20, 0x3404f29c03434f00a1a72208b⟩,
  ⟨(4744, 8628, 4), 20, 0x340513a9a5690c14c0c444161⟩,
  ⟨(4806, 24963, 2), 20, 0x39104809e28050d440c44050d⟩,
  ⟨(5164, 16661, 1), 20, 0x340c1409e03c0e12412149208⟩,
  ⟨(5164, 16661, 4), 20, 0x340c1409e03c0e12412143489⟩,
  ⟨(5164, 16661, 7), 19, 0x1a060a04f0356d090c16a886⟩,
  ⟨(5164, 16661, 11), 19, 0x1a060a04f11e0a0b50d41208⟩,
  ⟨(5164, 31130, 2), 20, 0x3406a01c6c1188b220880b4cd⟩,
  ⟨(5164, 31130, 11), 20, 0x534c448de5099a1511a90b601⟩,
  ⟨(5169, 27045, 7), 19, 0x1c88809e2404c1491a682e0a⟩,
  ⟨(5169, 30191, 3), 20, 0x340c1409e26a08d3b60623524⟩,
  ⟨(5169, 40036, 1), 20, 0x3116578a001c12d511014c104⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group4_checked : depthFiveAPCQIRepairWordsCase2Group4.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group5 : List CosetSolutionWord := [
  ⟨(5283, 2225, 4), 20, 0x3c17040de38214181a080c141⟩,
  ⟨(5283, 5106, 4), 20, 0x42c87801e0425a43060482c26⟩,
  ⟨(5384, 3960, 1), 20, 0x340c1409e06a8268182d8248d⟩,
  ⟨(5384, 3960, 5), 20, 0x3411058de5535043052d49209⟩,
  ⟨(5384, 3960, 7), 20, 0x340c1409e069c8b099a12208d⟩,
  ⟨(5384, 3960, 8), 20, 0x340c1409e069c866ada12208d⟩,
  ⟨(5384, 3960, 9), 20, 0x3411058de53c1013110441209⟩,
  ⟨(5384, 3960, 11), 20, 0x3411058de53c1015b52441209⟩,
  ⟨(5643, 9289, 1), 20, 0x340c1409e021e066852181c30⟩,
  ⟨(5643, 9289, 4), 20, 0x3410d309e2534f022e0880487⟩,
  ⟨(5650, 27074, 4), 20, 0x3410d309e26c101304f034026⟩,
  ⟨(6057, 7517, 5), 20, 0x3404f2b4054c0c481e0b825a9⟩,
  ⟨(6057, 8386, 1), 20, 0x33d038ade56860181d61305a8⟩,
  ⟨(6057, 8386, 5), 20, 0x3404c0b9e25b48b0a20622204⟩,
  ⟨(6099, 539, 2), 20, 0x3404f29c034356d410c4825ab⟩,
  ⟨(6106, 5320, 5), 20, 0x699d013c0e09a0922c90540c4⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group5_checked : depthFiveAPCQIRepairWordsCase2Group5.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group6 : List CosetSolutionWord := [
  ⟨(6387, 4987, 2), 20, 0x81c28581e04348b09c2482607⟩,
  ⟨(6818, 24735, 4), 20, 0x3116d2bc25404e469a078182b⟩,
  ⟨(6818, 24735, 7), 20, 0x3116d2bc25404e46ac8a0ac2b⟩,
  ⟨(6862, 5500, 5), 19, 0x204f3c0e08a8262414d59150⟩,
  ⟨(6862, 5500, 11), 20, 0x409e781c11390c169da981c27⟩,
  ⟨(7086, 4491, 5), 20, 0x33d038ade33ac904b4c121890⟩,
  ⟨(7086, 17371, 6), 19, 0x410b11c0f380a7140f050143⟩,
  ⟨(7086, 25274, 5), 20, 0x3410d309e22202a0982d404c4⟩,
  ⟨(7101, 29437, 1), 20, 0x3404f1a803485046a9a9825aa⟩,
  ⟨(7101, 33067, 0), 19, 0x188b695e3304ed4060880487⟩,
  ⟨(7101, 33067, 5), 19, 0x188b695e35c144434296848a⟩,
  ⟨(7101, 33067, 7), 19, 0x188b695e3304ed4b4296848a⟩,
  ⟨(7205, 19047, 5), 20, 0x534c448de33b601690cd21c2d⟩,
  ⟨(7205, 19047, 7), 20, 0x33d038ade3391645402d48550⟩,
  ⟨(7205, 32759, 4), 20, 0x33d038ade551121821a16c0e4⟩,
  ⟨(7213, 19220, 5), 20, 0x340c1409e26c0303a5a90c090⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group6_checked : depthFiveAPCQIRepairWordsCase2Group6.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group7 : List CosetSolutionWord := [
  ⟨(7396, 1492, 0), 19, 0x34cf03c310340a6a84d801a7⟩,
  ⟨(7401, 26126, 4), 20, 0x409e781c0f584d0385a1819ab⟩,
  ⟨(7401, 36151, 4), 19, 0x19e81c56f185a68202a821a4⟩,
  ⟨(7610, 38622, 9), 20, 0x409e781c113410d8242b81c8d⟩,
  ⟨(7893, 8569, 6), 20, 0x32caf11c43485248288882604⟩,
  ⟨(7899, 4150, 0), 20, 0x34011538ee2c1105c08968510⟩,
  ⟨(7899, 4150, 1), 20, 0x1284a685a5396017812f5b527⟩,
  ⟨(7899, 4150, 3), 20, 0x409e781c1122da4504d00c086⟩,
  ⟨(7899, 4150, 4), 20, 0x3411058de50c0e4336048182a⟩,
  ⟨(7899, 4150, 5), 20, 0x22c86685044b4e41440a8ae27⟩,
  ⟨(7899, 4150, 6), 20, 0x6ac2d540e4824271b0aa62d8a⟩,
  ⟨(7899, 4150, 7), 20, 0x3b4ed4920482c871440a8ae27⟩,
  ⟨(7899, 9750, 10), 19, 0x1201481e0390cd505214c086⟩,
  ⟨(8148, 27314, 5), 20, 0x3356e2bc6e2410481e086a606⟩,
  ⟨(8582, 14785, 5), 18, 0xe254087800e06154334031⟩,
  ⟨(8595, 27953, 6), 20, 0x3c02d581e2390c46a2060b606⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group7_checked : depthFiveAPCQIRepairWordsCase2Group7.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Part0 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase2Group0 ++
  depthFiveAPCQIRepairWordsCase2Group1 ++
  depthFiveAPCQIRepairWordsCase2Group2 ++
  depthFiveAPCQIRepairWordsCase2Group3 ++
  depthFiveAPCQIRepairWordsCase2Group4 ++
  depthFiveAPCQIRepairWordsCase2Group5 ++
  depthFiveAPCQIRepairWordsCase2Group6 ++
  depthFiveAPCQIRepairWordsCase2Group7

theorem depthFiveAPCQIRepairWordsCase2Part0_checked : depthFiveAPCQIRepairWordsCase2Part0.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase2Part0,
    depthFiveAPCQIRepairWordsCase2Group0_checked,
    depthFiveAPCQIRepairWordsCase2Group1_checked,
    depthFiveAPCQIRepairWordsCase2Group2_checked,
    depthFiveAPCQIRepairWordsCase2Group3_checked,
    depthFiveAPCQIRepairWordsCase2Group4_checked,
    depthFiveAPCQIRepairWordsCase2Group5_checked,
    depthFiveAPCQIRepairWordsCase2Group6_checked,
    depthFiveAPCQIRepairWordsCase2Group7_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
