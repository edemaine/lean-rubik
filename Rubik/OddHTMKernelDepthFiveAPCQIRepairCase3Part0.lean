module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase3Group0 : List CosetSolutionWord := [
  ⟨(12, 12476, 10), 20, 0xacaf14045699a721a0709829⟩,
  ⟨(12, 19385, 10), 19, 0x1c6f29da47ae06090c46ae04⟩,
  ⟨(12, 27953, 3), 20, 0x9a0b8206f1b6060a82d8202d⟩,
  ⟨(23, 32751, 4), 20, 0x38de53b4910b5244c08d30530⟩,
  ⟨(163, 32499, 5), 19, 0x1da378da78a6075b4288054d⟩,
  ⟨(183, 31127, 0), 20, 0x7b550220270ada4401c40a050⟩,
  ⟨(183, 31127, 5), 20, 0x3b46f1b4ef24121699a86912d⟩,
  ⟨(230, 12386, 5), 20, 0x6808f3c0e2219aa684d05b428⟩,
  ⟨(230, 14548, 0), 20, 0x3b46f1b4f13b424411a86a02d⟩,
  ⟨(230, 14548, 2), 20, 0x3b46f1b4ef434ed5056480608⟩,
  ⟨(230, 14548, 4), 20, 0x3b46f1b4f1540244b4280a42d⟩,
  ⟨(230, 14548, 5), 20, 0x3b46f1b4f1540244b4296a02d⟩,
  ⟨(230, 14548, 6), 19, 0x1da378da77a1a43b50d24089⟩,
  ⟨(230, 14548, 8), 19, 0x1da378da77a4903910480608⟩,
  ⟨(430, 13588, 4), 20, 0xc10d309e23b4e45920a6a5a1⟩,
  ⟨(430, 27060, 4), 20, 0x3b46f1c14f3054482c2d81a0a⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group0_checked : depthFiveAPCQIRepairWordsCase3Group0.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group1 : List CosetSolutionWord := [
  ⟨(430, 27060, 9), 20, 0x3b46f1c14f304e16ac8d819a7⟩,
  ⟨(430, 40014, 4), 20, 0x38de53b48f435500a42d80608⟩,
  ⟨(430, 40014, 8), 20, 0x38de53b48f435500a1a123489⟩,
  ⟨(430, 40014, 9), 19, 0x1c6f29e01799a76856d50486⟩,
  ⟨(711, 12830, 7), 20, 0xc10d309e268561828262202a⟩,
  ⟨(885, 13194, 3), 20, 0x3b46f1b4f10c1214116d0b54d⟩,
  ⟨(1116, 14349, 2), 20, 0xc0c1409e0219446c14d22201⟩,
  ⟨(1382, 15042, 6), 20, 0xc10d309e08202b0a1a80a5a1⟩,
  ⟨(1447, 26050, 4), 20, 0x3a88a6240e1348609e0624170⟩,
  ⟨(1638, 25665, 0), 20, 0xc10d309e0386075c08722c2d⟩,
  ⟨(1638, 27274, 6), 20, 0x38de53b48f592060a09058510⟩,
  ⟨(2080, 6050, 8), 20, 0x3b46f1c1513402a0a48981130⟩,
  ⟨(2900, 23436, 0), 20, 0x3b46f1b4ef591012260823424⟩,
  ⟨(2900, 23436, 4), 20, 0x3b46f1b4ef3410d8220823424⟩,
  ⟨(2999, 14590, 1), 20, 0x38de53b4913c0f00a60439170⟩,
  ⟨(2999, 14590, 6), 20, 0x3b46f1c14f4060a6a08d82486⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group1_checked : depthFiveAPCQIRepairWordsCase3Group1.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group2 : List CosetSolutionWord := [
  ⟨(2999, 14590, 7), 20, 0x38de53b491384e46982d3c170⟩,
  ⟨(2999, 14590, 8), 20, 0x3b46f1c14f3402a6c0266a60b⟩,
  ⟨(2999, 14605, 0), 20, 0xacaf11c43819a60a9a88208a⟩,
  ⟨(2999, 23522, 10), 20, 0xacaf140456a2060a1a60a02b⟩,
  ⟨(3056, 29999, 1), 20, 0x6808f534e30ac860a02d82c88⟩,
  ⟨(3056, 29999, 10), 20, 0x6808f534e30ac8b8220121888⟩,
  ⟨(3070, 29998, 4), 20, 0xacac0b9e5312070c1244b429⟩,
  ⟨(3084, 25832, 8), 20, 0x3b46f1b4ef0ac8d21c8853570⟩,
  ⟨(3084, 27267, 5), 20, 0x3b46f1b4f14357021e0b80607⟩,
  ⟨(3095, 24657, 2), 20, 0x3b46f1c14f585613c0ed0b489⟩,
  ⟨(3095, 24657, 8), 17, 0x4541645856d315e35b428⟩,
  ⟨(3309, 23749, 5), 20, 0x38de53b48f491448260121a0a⟩,
  ⟨(3309, 23749, 6), 19, 0x6086984f12a070ac2a825a4⟩,
  ⟨(3309, 29944, 4), 19, 0x6060a04f118244053031150⟩,
  ⟨(3309, 29944, 8), 20, 0x3b46f1c14f434e90b570590c4⟩,
  ⟨(3309, 29944, 9), 19, 0x1da378e0a7a4860b4c15c164⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group2_checked : depthFiveAPCQIRepairWordsCase3Group2.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group3 : List CosetSolutionWord := [
  ⟨(3633, 12416, 6), 18, 0x2d5b8af1b0c13c12d5c026⟩,
  ⟨(3636, 8379, 4), 20, 0x38de53b48f691a86a1248208d⟩,
  ⟨(3636, 11855, 11), 20, 0x38de53b48f3c02d340cb82c8d⟩,
  ⟨(3647, 37791, 0), 20, 0xbd038ade30b4c1234cd39164⟩,
  ⟨(3780, 21696, 2), 19, 0x1da378e0a7988a2182b69828⟩,
  ⟨(3783, 4956, 9), 20, 0xc0c1409e2534d0484903b601⟩,
  ⟨(3783, 21036, 4), 20, 0x3b46f1b4ef32c2d4920b69121⟩,
  ⟨(4137, 16772, 11), 20, 0xacac239e533427691213c161⟩,
  ⟨(4211, 16227, 5), 20, 0xc04f2a845334cd4056d22427⟩,
  ⟨(4212, 20272, 1), 20, 0x38de53b491692044b4e13a42a⟩,
  ⟨(4212, 20272, 3), 20, 0x38de53b491692044054d42887⟩,
  ⟨(4212, 20272, 5), 20, 0x38de53b49169204340e13282a⟩,
  ⟨(4212, 20272, 7), 20, 0x38de53b49169204404f05b509⟩,
  ⟨(4212, 20272, 11), 19, 0x1c6f29da48b4902202781887⟩,
  ⟨(4215, 22318, 5), 20, 0x3b46f1b4f10912480530490c1⟩,
  ⟨(4391, 23476, 3), 19, 0x6060a04f0352d090f05c028⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group3_checked : depthFiveAPCQIRepairWordsCase3Group3.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group4 : List CosetSolutionWord := [
  ⟨(4391, 23476, 4), 19, 0x6060a04f0356d090c169c2b⟩,
  ⟨(4391, 23476, 10), 19, 0x6060a04f11e0a0b50d4c028⟩,
  ⟨(4519, 29998, 4), 19, 0x3081384ef09dc160a0078521⟩,
  ⟨(4542, 21772, 11), 20, 0x6808f3c0e2685013c16d22489⟩,
  ⟨(4557, 18155, 1), 20, 0x3b46f1b4ef5408a6a5b022da6⟩,
  ⟨(4744, 8628, 4), 20, 0xc0513a9a5690c14c0c444161⟩,
  ⟨(4806, 24963, 2), 19, 0x1da378da78997022a066a1aa⟩,
  ⟨(5164, 16661, 1), 20, 0xc0c1409e03c0e12412149208⟩,
  ⟨(5164, 16661, 4), 20, 0xc0c1409e03c0e12412143489⟩,
  ⟨(5164, 16661, 7), 19, 0x6060a04f0356d090c16a886⟩,
  ⟨(5164, 16661, 11), 19, 0x6060a04f11e0a0b50d41208⟩,
  ⟨(5164, 31130, 2), 20, 0x6a024489e232c2b819a439170⟩,
  ⟨(5164, 31130, 11), 20, 0x6a024489e232c2b82c2d3b4d0⟩,
  ⟨(5169, 27045, 7), 20, 0x9888809e2404c1491a682e0a⟩,
  ⟨(5169, 30191, 3), 19, 0x1c6f29da47a9a48260a0a1a1⟩,
  ⟨(5169, 40036, 1), 20, 0x38de53b48f3288b691a8234d0⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group4_checked : depthFiveAPCQIRepairWordsCase3Group4.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group5 : List CosetSolutionWord := [
  ⟨(5283, 2225, 4), 20, 0x38de53b48f6a60922c870c024⟩,
  ⟨(5283, 5106, 4), 20, 0x38de53b4910c10d48490310cb⟩,
  ⟨(5384, 3960, 1), 20, 0x38de53b49169204340cb821a7⟩,
  ⟨(5384, 3960, 5), 20, 0x38de53b491692044050909a0a⟩,
  ⟨(5384, 3960, 7), 19, 0x1c6f29da48b4902202782da7⟩,
  ⟨(5384, 3960, 8), 19, 0x1c6f29da48b49021a070a60a⟩,
  ⟨(5384, 3960, 9), 20, 0x38de53b49169204590f032a0a⟩,
  ⟨(5384, 3960, 11), 19, 0x1c6f29da48b49021a0a225a7⟩,
  ⟨(5643, 9289, 1), 20, 0x3b46f1b4ef32c2d4348b0b530⟩,
  ⟨(5643, 9289, 4), 19, 0x1da378da77aa014b48b0b530⟩,
  ⟨(5650, 27074, 4), 20, 0xc10d309e26c101304f034026⟩,
  ⟨(6057, 7517, 5), 20, 0x3b46f1c14f0b4d0310c440541⟩,
  ⟨(6057, 8386, 1), 19, 0x2a062413049028801e402204⟩,
  ⟨(6057, 8386, 5), 20, 0x3b46f1b4f15860a0a20622c27⟩,
  ⟨(6099, 539, 2), 20, 0x3b46f1c1512282d099a982da4⟩,
  ⟨(6106, 5320, 5), 20, 0x3b46f1c14f3110d0c0e15c144⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group5_checked : depthFiveAPCQIRepairWordsCase3Group5.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group6 : List CosetSolutionWord := [
  ⟨(6387, 4987, 2), 18, 0x1a7138aa608b0390cd09a0b⟩,
  ⟨(6818, 24735, 4), 20, 0x3b46f1b4f10b4244b4274860a⟩,
  ⟨(6818, 24735, 7), 19, 0x1da378da7885a1225a1591a7⟩,
  ⟨(6862, 5500, 5), 20, 0x69c43381e3690c1305b03c10d⟩,
  ⟨(6862, 5500, 11), 20, 0x69c43381e3691704b4e16c0cd⟩,
  ⟨(7086, 4491, 5), 20, 0xbd038ade33ac904b4c121890⟩,
  ⟨(7086, 17371, 6), 20, 0x6c46d03471435105402882da4⟩,
  ⟨(7086, 25274, 5), 20, 0xc10d309e22202a0982d404c4⟩,
  ⟨(7101, 29437, 1), 20, 0x3b46f1b4f10982781dab810c4⟩,
  ⟨(7101, 33067, 0), 19, 0x48b695e3304ed4060880487⟩,
  ⟨(7101, 33067, 5), 19, 0x48b695e35c144434296848a⟩,
  ⟨(7101, 33067, 7), 19, 0x48b695e3304ed4b4296848a⟩,
  ⟨(7205, 19047, 5), 20, 0x38de53c02f33509234d05048b⟩,
  ⟨(7205, 19047, 7), 20, 0x38de53c02f334ed0ada65b606⟩,
  ⟨(7205, 32759, 4), 20, 0x3b46f1c14f691a881a086a1ab⟩,
  ⟨(7213, 19220, 5), 20, 0x38de53b48f491aa240c46c101⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group6_checked : depthFiveAPCQIRepairWordsCase3Group6.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group7 : List CosetSolutionWord := [
  ⟨(7396, 1492, 0), 19, 0x4c16a42a81da81b861828e1⟩,
  ⟨(7401, 26126, 4), 19, 0x20302356181e0708dc5585a1⟩,
  ⟨(7401, 36151, 4), 19, 0x1c6f29da479201440ed22024⟩,
  ⟨(7610, 38622, 9), 20, 0x1c02609c8d30510508e170520⟩,
  ⟨(7893, 8569, 6), 20, 0x3b46f1b4ef491aa24130240e4⟩,
  ⟨(7899, 4150, 0), 20, 0x3b46f1b4f1540244b4296a5a4⟩,
  ⟨(7899, 4150, 1), 20, 0x3b46f1b4ef32a013c1100b428⟩,
  ⟨(7899, 4150, 3), 20, 0x3b46f1b4ef32a015352480609⟩,
  ⟨(7899, 4150, 4), 20, 0x3b46f1c14f412086920621a09⟩,
  ⟨(7899, 4150, 5), 19, 0x1da378da77a490391300b428⟩,
  ⟨(7899, 4150, 6), 19, 0x1da378da77a1a4541100b428⟩,
  ⟨(7899, 4150, 7), 20, 0x3b46f1b4ef491413b5700b428⟩,
  ⟨(7899, 9750, 10), 20, 0x6a024489e06a2092408d49110⟩,
  ⟨(8148, 27314, 5), 20, 0xb56e2bc6e2410481e086a606⟩,
  ⟨(8582, 14785, 5), 20, 0x3b46f1b4ef3b429804cd484e1⟩,
  ⟨(8595, 27953, 6), 19, 0x340479e07019b009c886a609⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group7_checked : depthFiveAPCQIRepairWordsCase3Group7.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Part0 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase3Group0 ++
  depthFiveAPCQIRepairWordsCase3Group1 ++
  depthFiveAPCQIRepairWordsCase3Group2 ++
  depthFiveAPCQIRepairWordsCase3Group3 ++
  depthFiveAPCQIRepairWordsCase3Group4 ++
  depthFiveAPCQIRepairWordsCase3Group5 ++
  depthFiveAPCQIRepairWordsCase3Group6 ++
  depthFiveAPCQIRepairWordsCase3Group7

theorem depthFiveAPCQIRepairWordsCase3Part0_checked : depthFiveAPCQIRepairWordsCase3Part0.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase3Part0,
    depthFiveAPCQIRepairWordsCase3Group0_checked,
    depthFiveAPCQIRepairWordsCase3Group1_checked,
    depthFiveAPCQIRepairWordsCase3Group2_checked,
    depthFiveAPCQIRepairWordsCase3Group3_checked,
    depthFiveAPCQIRepairWordsCase3Group4_checked,
    depthFiveAPCQIRepairWordsCase3Group5_checked,
    depthFiveAPCQIRepairWordsCase3Group6_checked,
    depthFiveAPCQIRepairWordsCase3Group7_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
