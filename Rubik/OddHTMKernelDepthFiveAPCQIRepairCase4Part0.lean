module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase4Group0 : List CosetSolutionWord := [
  ⟨(12, 12476, 10), 20, 0x3acaf14045699a721a0709829⟩,
  ⟨(12, 19385, 10), 20, 0x41104809e2684ed490f031206⟩,
  ⟨(12, 27953, 3), 19, 0x220b8206f1b6060a82d8202d⟩,
  ⟨(23, 32751, 4), 20, 0x41104809e2310f04b4300a60a⟩,
  ⟨(163, 32499, 5), 19, 0x9e781c115920a225a9691b0⟩,
  ⟨(183, 31127, 0), 20, 0x13cf0381af484c122e09229a1⟩,
  ⟨(183, 31127, 5), 19, 0x9e781c1134121225ab0a9a1⟩,
  ⟨(230, 12386, 5), 20, 0x20aa199c0685a621941385a4⟩,
  ⟨(230, 14548, 0), 20, 0x20aa199c26ac272188923510⟩,
  ⟨(230, 14548, 2), 20, 0x3c11058de50c0e45848d21a0a⟩,
  ⟨(230, 14548, 4), 20, 0x20aa199c26a20b21c2668530⟩,
  ⟨(230, 14548, 5), 20, 0x20aa199c06c12482c900a9aa⟩,
  ⟨(230, 14548, 6), 20, 0x20aa199c26a20b2288b23510⟩,
  ⟨(230, 14548, 8), 19, 0x9e781c11218903c0c4811a6⟩,
  ⟨(430, 13588, 4), 20, 0x3c10d309e23b4e45920a6a5a1⟩,
  ⟨(430, 27060, 4), 20, 0x3c0c1409e0824882342622490⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group0_checked : depthFiveAPCQIRepairWordsCase4Group0.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group1 : List CosetSolutionWord := [
  ⟨(430, 27060, 9), 20, 0x3c0c1409e23b4c122c8d4b524⟩,
  ⟨(430, 40014, 4), 20, 0x3bd038ade3390d0505a44b4e4⟩,
  ⟨(430, 40014, 8), 20, 0x3c11058de53b48d09a07684cd⟩,
  ⟨(430, 40014, 9), 19, 0x10550cce0350482c8b234ca⟩,
  ⟨(711, 12830, 7), 20, 0x3c10d309e268561828262202a⟩,
  ⟨(885, 13194, 3), 20, 0x1a9a168d4038a0a4410e5b542⟩,
  ⟨(1116, 14349, 2), 20, 0x3c0c1409e0219446c14d22201⟩,
  ⟨(1382, 15042, 6), 20, 0x3c10d309e08202b0a1a80a5a1⟩,
  ⟨(1447, 26050, 4), 20, 0x4417040de50b608691a169c2b⟩,
  ⟨(1638, 25665, 0), 18, 0xd033d0289543808ed81c87⟩,
  ⟨(1638, 27274, 6), 19, 0x1dc76116578d01821246ada6⟩,
  ⟨(2080, 6050, 8), 20, 0x4417040de58114d586080a609⟩,
  ⟨(2900, 23436, 0), 20, 0x3acac0b9e3591a4535043410d⟩,
  ⟨(2900, 23436, 4), 19, 0x1e086984f11141821aa0a48b⟩,
  ⟨(2999, 14590, 1), 20, 0x3bd038ade50b6078182449104⟩,
  ⟨(2999, 14590, 6), 20, 0x3bd038ade50b60a6adb041104⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group1_checked : depthFiveAPCQIRepairWordsCase4Group1.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group2 : List CosetSolutionWord := [
  ⟨(2999, 14590, 7), 20, 0x20aa199c2384f0091104b524⟩,
  ⟨(2999, 14590, 8), 19, 0x10550cce14024390d04b524⟩,
  ⟨(2999, 14605, 0), 18, 0x1643c00f02dab810c143424⟩,
  ⟨(2999, 23522, 10), 20, 0x3acaf140456a2060a1a60a02b⟩,
  ⟨(3056, 29999, 1), 20, 0x13cf0381af384d00a8860b4f0⟩,
  ⟨(3056, 29999, 10), 20, 0x13cf0381af384d009c2624150⟩,
  ⟨(3070, 29998, 4), 20, 0x3acac0b9e5312070c1244b429⟩,
  ⟨(3084, 25832, 8), 19, 0x402d501e2491646c10438606⟩,
  ⟨(3084, 27267, 5), 20, 0x31201481e23288d4c0d03c089⟩,
  ⟨(3095, 24657, 2), 19, 0x11482348d0988940dc333486⟩,
  ⟨(3095, 24657, 8), 18, 0x1a7205245856d315e35b428⟩,
  ⟨(3309, 23749, 5), 20, 0x3c10d309e0385a7091013c0cd⟩,
  ⟨(3309, 23749, 6), 19, 0x1e086984f12a070ac2a825a4⟩,
  ⟨(3309, 29944, 4), 19, 0x1e060a04f118244053031150⟩,
  ⟨(3309, 29944, 8), 20, 0x3c0c1409e2304875c124584f0⟩,
  ⟨(3309, 29944, 9), 20, 0x3c0c1409e2304880a08969c8a⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group2_checked : depthFiveAPCQIRepairWordsCase4Group2.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group3 : List CosetSolutionWord := [
  ⟨(3633, 12416, 6), 19, 0x2c87801e0310ed821a980521⟩,
  ⟨(3636, 8379, 4), 20, 0x4417040de3586013b4c453427⟩,
  ⟨(3636, 11855, 11), 20, 0x3bd038ade30b56d8053054026⟩,
  ⟨(3647, 37791, 0), 20, 0x3bd038ade30b4c1234cd39164⟩,
  ⟨(3780, 21696, 2), 20, 0x13cf0381af099ab240c46c0f0⟩,
  ⟨(3783, 4956, 9), 20, 0x3c0c1409e2534d0484903b601⟩,
  ⟨(3783, 21036, 4), 19, 0x9e781c0f684d0490c4334c1⟩,
  ⟨(4137, 16772, 11), 20, 0x3acac239e533427691213c161⟩,
  ⟨(4211, 16227, 5), 18, 0x4f3c0e0891704b60822c8a⟩,
  ⟨(4212, 20272, 1), 20, 0x3c11058de53c12d34110485a8⟩,
  ⟨(4212, 20272, 3), 20, 0x3c11058de53c1013113044029⟩,
  ⟨(4212, 20272, 5), 20, 0x4402b681e0811013b56d090cd⟩,
  ⟨(4212, 20272, 7), 20, 0x3c0c1409e069c866ada122604⟩,
  ⟨(4212, 20272, 11), 20, 0x4402b681e0811013b4c46c16d⟩,
  ⟨(4215, 22318, 5), 19, 0x9e781c11690c13c1300b48a⟩,
  ⟨(4391, 23476, 3), 19, 0x1e060a04f0352d090f05c028⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group3_checked : depthFiveAPCQIRepairWordsCase4Group3.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group4 : List CosetSolutionWord := [
  ⟨(4391, 23476, 4), 19, 0x1e060a04f0356d090c169c2b⟩,
  ⟨(4391, 23476, 10), 19, 0x1e060a04f11e0a0b50d4c028⟩,
  ⟨(4519, 29998, 4), 19, 0x5a4335015c10433c4988962⟩,
  ⟨(4542, 21772, 11), 19, 0x9e781c0f0a1a721a0169c28⟩,
  ⟨(4557, 18155, 1), 19, 0x9e781c11311616ada85060b⟩,
  ⟨(4744, 8628, 4), 20, 0x3c0513a9a5690c14c0c444161⟩,
  ⟨(4806, 24963, 2), 20, 0x41104809e28050d440c44050d⟩,
  ⟨(5164, 16661, 1), 20, 0x3c0c1409e03c0e12412149208⟩,
  ⟨(5164, 16661, 4), 20, 0x3c0c1409e03c0e12412143489⟩,
  ⟨(5164, 16661, 7), 19, 0x1e060a04f0356d090c16a886⟩,
  ⟨(5164, 16661, 11), 19, 0x1e060a04f11e0a0b50d41208⟩,
  ⟨(5164, 31130, 2), 20, 0x20aa199c26982b829b0411b0⟩,
  ⟨(5164, 31130, 11), 20, 0x20aa199c0685b05b4cd090cd⟩,
  ⟨(5169, 27045, 7), 19, 0x2088809e2404c1491a682e0a⟩,
  ⟨(5169, 30191, 3), 20, 0x3c0c1409e26a08d3b60623524⟩,
  ⟨(5169, 40036, 1), 20, 0x5bcf1395e30b608091ab22161⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group4_checked : depthFiveAPCQIRepairWordsCase4Group4.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group5 : List CosetSolutionWord := [
  ⟨(5283, 2225, 4), 20, 0x4417040de38214181a080c141⟩,
  ⟨(5283, 5106, 4), 19, 0x2c87801e0425a43060482c26⟩,
  ⟨(5384, 3960, 1), 20, 0x3c0c1409e06a8268182d8248d⟩,
  ⟨(5384, 3960, 5), 20, 0x3c11058de5535043052d49209⟩,
  ⟨(5384, 3960, 7), 20, 0x3c0c1409e069c8b099a12208d⟩,
  ⟨(5384, 3960, 8), 20, 0x3c0c1409e069c866ada12208d⟩,
  ⟨(5384, 3960, 9), 20, 0x3c11058de53c1013110441209⟩,
  ⟨(5384, 3960, 11), 20, 0x3c11058de53c1015b52441209⟩,
  ⟨(5643, 9289, 1), 19, 0x9e781c0f684d0490c433570⟩,
  ⟨(5643, 9289, 4), 19, 0x9e781c0f684d04916d304d0⟩,
  ⟨(5650, 27074, 4), 20, 0x3c10d309e26c101304f034026⟩,
  ⟨(6057, 7517, 5), 18, 0x4f3c0e0890ca21c8d404e1⟩,
  ⟨(6057, 8386, 1), 20, 0x3bd038ade56860181d61305a8⟩,
  ⟨(6057, 8386, 5), 19, 0x9e781c1122e07691302408a⟩,
  ⟨(6099, 539, 2), 20, 0x3c04f29c034356d410c4825ab⟩,
  ⟨(6106, 5320, 5), 20, 0x13cf0381b13348981db040541⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group5_checked : depthFiveAPCQIRepairWordsCase4Group5.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group6 : List CosetSolutionWord := [
  ⟨(6387, 4987, 2), 18, 0x141531207008b8182881110⟩,
  ⟨(6818, 24735, 4), 19, 0x2c87801e049208805444402b⟩,
  ⟨(6818, 24735, 7), 19, 0x9e781c110988d0b4f00ada7⟩,
  ⟨(6862, 5500, 5), 18, 0x4f3c0e08a8262414d59150⟩,
  ⟨(6862, 5500, 11), 19, 0x9e781c11390c169da981c27⟩,
  ⟨(7086, 4491, 5), 20, 0x3bd038ade33ac904b4c121890⟩,
  ⟨(7086, 17371, 6), 20, 0x4402d581e23112d310f033430⟩,
  ⟨(7086, 25274, 5), 20, 0x3c10d309e22202a0982d404c4⟩,
  ⟨(7101, 29437, 1), 20, 0x3c04f1a803485046a9a9825aa⟩,
  ⟨(7101, 33067, 0), 19, 0x1c8b695e3304ed4060880487⟩,
  ⟨(7101, 33067, 5), 19, 0x1c8b695e35c144434296848a⟩,
  ⟨(7101, 33067, 7), 19, 0x1c8b695e3304ed4b4296848a⟩,
  ⟨(7205, 19047, 5), 19, 0x10550cce035300ae0b810ca⟩,
  ⟨(7205, 19047, 7), 20, 0x3bd038ade3391645402d48550⟩,
  ⟨(7205, 32759, 4), 20, 0x3bd038ade551121821a16c0e4⟩,
  ⟨(7213, 19220, 5), 20, 0x3c0c1409e26c0303a5a90c090⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group6_checked : depthFiveAPCQIRepairWordsCase4Group6.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group7 : List CosetSolutionWord := [
  ⟨(7396, 1492, 0), 20, 0x41104809e2441415b4300a087⟩,
  ⟨(7401, 26126, 4), 19, 0x9e781c0f584d0385a1819ab⟩,
  ⟨(7401, 36151, 4), 19, 0x1de81c56f185a68202a821a4⟩,
  ⟨(7610, 38622, 9), 19, 0x9e781c113410d8242b81c8d⟩,
  ⟨(7893, 8569, 6), 20, 0x3acaf11c43485248288882604⟩,
  ⟨(7899, 4150, 0), 20, 0x20aa199c2699a781a0981101⟩,
  ⟨(7899, 4150, 1), 20, 0x20aa199c06c10d22da481c8a⟩,
  ⟨(7899, 4150, 3), 19, 0x9e781c1122da4504d00c086⟩,
  ⟨(7899, 4150, 4), 20, 0x3c11058de50c0e4336048182a⟩,
  ⟨(7899, 4150, 5), 20, 0x20aa199c2699a782c8923521⟩,
  ⟨(7899, 4150, 6), 20, 0x20aa199c06c10d22da482827⟩,
  ⟨(7899, 4150, 7), 20, 0x20aa199c06c12481a016a88a⟩,
  ⟨(7899, 9750, 10), 20, 0x31201481e0390cd505214c086⟩,
  ⟨(8148, 27314, 5), 19, 0x9e781c0f6a08b221ab225a8⟩,
  ⟨(8582, 14785, 5), 20, 0x69201501e0310cd0a48d2288b⟩,
  ⟨(8595, 27953, 6), 20, 0x4402d581e2390c46a2060b606⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group7_checked : depthFiveAPCQIRepairWordsCase4Group7.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Part0 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase4Group0 ++
  depthFiveAPCQIRepairWordsCase4Group1 ++
  depthFiveAPCQIRepairWordsCase4Group2 ++
  depthFiveAPCQIRepairWordsCase4Group3 ++
  depthFiveAPCQIRepairWordsCase4Group4 ++
  depthFiveAPCQIRepairWordsCase4Group5 ++
  depthFiveAPCQIRepairWordsCase4Group6 ++
  depthFiveAPCQIRepairWordsCase4Group7

theorem depthFiveAPCQIRepairWordsCase4Part0_checked : depthFiveAPCQIRepairWordsCase4Part0.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase4Part0,
    depthFiveAPCQIRepairWordsCase4Group0_checked,
    depthFiveAPCQIRepairWordsCase4Group1_checked,
    depthFiveAPCQIRepairWordsCase4Group2_checked,
    depthFiveAPCQIRepairWordsCase4Group3_checked,
    depthFiveAPCQIRepairWordsCase4Group4_checked,
    depthFiveAPCQIRepairWordsCase4Group5_checked,
    depthFiveAPCQIRepairWordsCase4Group6_checked,
    depthFiveAPCQIRepairWordsCase4Group7_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
