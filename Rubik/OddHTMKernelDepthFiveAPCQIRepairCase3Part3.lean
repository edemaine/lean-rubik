module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase3Group24 : List CosetSolutionWord := [
  ⟨(29385, 16175, 6), 20, 0x6808f534e309a0b0a02d81a08⟩,
  ⟨(29436, 32151, 3), 20, 0x38de53b48f304e9090c182da1⟩,
  ⟨(29447, 15633, 1), 20, 0x2b8ac79ca72342a61d8778486⟩,
  ⟨(29447, 24262, 4), 19, 0x6060a04f034d00ada43a5b0⟩,
  ⟨(30091, 19715, 7), 19, 0x3623681a37ac26240c482e0a⟩,
  ⟨(30091, 24474, 7), 19, 0x1da378da78994148609804f0⟩,
  ⟨(30091, 24474, 8), 20, 0x3b46f1b4f13282653428804f0⟩,
  ⟨(30457, 6973, 5), 20, 0x3b46f1b4ef3b428240c14c0f0⟩,
  ⟨(30481, 24158, 9), 19, 0x48b695e550504822060c164⟩,
  ⟨(30677, 31713, 6), 20, 0x711a2706205114181a0623488⟩,
  ⟨(31104, 22188, 0), 20, 0xc04f2b44568504585213c0c1⟩,
  ⟨(31297, 2560, 5), 20, 0xbd038ade36994d0b60b0b564⟩,
  ⟨(31344, 24225, 9), 19, 0x1da378e0a7a02d229a4311a8⟩,
  ⟨(31344, 24230, 4), 19, 0x48b695e3305504c0898048a⟩,
  ⟨(31344, 24230, 10), 19, 0x48b695e3434e15c0898048a⟩,
  ⟨(31344, 39267, 10), 20, 0xbd038ade33c0c9805014b48a⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group24_checked : depthFiveAPCQIRepairWordsCase3Group24.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group25 : List CosetSolutionWord := [
  ⟨(31358, 20276, 11), 20, 0xada589d4d02c90305015b524⟩,
  ⟨(31497, 37656, 2), 20, 0x3b46f1b4f1091044852d59204⟩,
  ⟨(31497, 37656, 3), 20, 0x3b46f1b4f10b4244060850607⟩,
  ⟨(31497, 37656, 9), 20, 0x3b46f1c151235046ada1425b0⟩,
  ⟨(31593, 38625, 1), 20, 0x6808f534e309a066a1a122e09⟩,
  ⟨(31593, 38625, 10), 20, 0x711a270622386088188869c24⟩,
  ⟨(31936, 1215, 0), 20, 0x38de53b48f3a5b0234c122e06⟩,
  ⟨(32273, 20670, 1), 20, 0x3b46f1c14f5b48d82c900c14d⟩,
  ⟨(32314, 26274, 4), 20, 0x3b46f1b4ef5c02b684cd3402b⟩,
  ⟨(32555, 39739, 7), 20, 0x38de53c02f3ac8d240e441150⟩,
  ⟨(32555, 39739, 8), 20, 0x3b46f1c151235043112d09827⟩,
  ⟨(32555, 39739, 9), 19, 0x1c6f29e017a4300b4e1404f0⟩,
  ⟨(32583, 5229, 11), 20, 0x3b46f1c14f4110d81a0a69170⟩,
  ⟨(32583, 15956, 5), 18, 0x2b0a9a66ac8181c6e1a60e⟩,
  ⟨(32822, 30704, 2), 20, 0x3b46f1c1516adaa0916d811ab⟩,
  ⟨(32822, 34310, 3), 20, 0xc0c1409e23b6016a60669da1⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group25_checked : depthFiveAPCQIRepairWordsCase3Group25.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group26 : List CosetSolutionWord := [
  ⟨(32926, 28886, 3), 20, 0x6c46d0346f305244c0c48188b⟩,
  ⟨(33245, 34497, 6), 20, 0x3b46f1c14f09c2b81d700a08b⟩,
  ⟨(33253, 34024, 0), 20, 0x38de53b49169204341443ae07⟩,
  ⟨(33253, 34024, 1), 20, 0x38de53b49169204340cb821aa⟩,
  ⟨(33253, 34024, 2), 20, 0x38de53b49169204404f03a607⟩,
  ⟨(33253, 34024, 4), 19, 0x1c6f29da48b49022c87821aa⟩,
  ⟨(33253, 34024, 11), 19, 0x1c6f29da48b49021a0a225aa⟩,
  ⟨(33468, 38817, 5), 20, 0x38de53c0316988d5b42d4410d⟩,
  ⟨(33774, 3550, 1), 20, 0x9888809e2310e12410123524⟩,
  ⟨(34058, 28256, 3), 20, 0x3b46f1c1512416d0a8303c124⟩,
  ⟨(34065, 2151, 2), 20, 0x3b46f1b4f13b4f0590d04c0d0⟩,
  ⟨(34113, 20287, 0), 19, 0x2c3059c306860b1b8a86a087⟩,
  ⟨(34113, 21870, 1), 19, 0x5486a02d0c144409e401e04⟩,
  ⟨(34145, 11545, 11), 20, 0x3b46f1b4ef090ca0a20144088⟩,
  ⟨(34145, 23921, 1), 20, 0xc0513a9a5690c141161434d0⟩,
  ⟨(34145, 23921, 4), 20, 0xc0513a9a5690c14c16d41170⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group26_checked : depthFiveAPCQIRepairWordsCase3Group26.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group27 : List CosetSolutionWord := [
  ⟨(34145, 23921, 9), 20, 0xc0513a9a569170434c149170⟩,
  ⟨(34202, 34281, 0), 20, 0x3b46f1b4f13b4244c08982601⟩,
  ⟨(34202, 34281, 1), 19, 0x1da378da77a4905052d24088⟩,
  ⟨(34202, 34281, 2), 20, 0x3b46f1b4f1540244060882601⟩,
  ⟨(34202, 34281, 5), 20, 0x3b46f1b4ef4348658501691a9⟩,
  ⟨(34204, 5407, 4), 20, 0x3b46f1b4f169888235444b4e1⟩,
  ⟨(34332, 28435, 11), 20, 0x3b46f1c14f091644b6098114d⟩,
  ⟨(34712, 27474, 5), 20, 0x38de53b48f491448260121a07⟩,
  ⟨(34712, 27474, 6), 19, 0x6086984f12a070a08769a01⟩,
  ⟨(34712, 38260, 5), 20, 0x3b46f1c14f32a06690cd33561⟩,
  ⟨(34712, 38260, 7), 20, 0x3b46f1c14f434d009a07484c1⟩,
  ⟨(34712, 38260, 8), 19, 0x1da378e0a7a4860b4c1304c1⟩,
  ⟨(34871, 16463, 10), 20, 0xc10d309e221c2d340270a206⟩,
  ⟨(34905, 27748, 0), 19, 0x6086984f110ed3054d34026⟩,
  ⟨(34905, 27748, 7), 20, 0x3b46f1b4ef5912d824290c024⟩,
  ⟨(35024, 8030, 3), 19, 0x1da378da7784ca8116159204⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group27_checked : depthFiveAPCQIRepairWordsCase3Group27.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group28 : List CosetSolutionWord := [
  ⟨(35300, 32888, 9), 20, 0xc04f1a803534cd335300a608⟩,
  ⟨(35808, 32400, 5), 20, 0x9888809e24056d22c8b22c90⟩,
  ⟨(36307, 492, 0), 20, 0x3b46f1c14f3114d2348682601⟩,
  ⟨(36479, 5506, 6), 20, 0x38de53b48f3910469da9090ed⟩,
  ⟨(36505, 18991, 9), 20, 0x9888809e2405704b49022209⟩,
  ⟨(36505, 19058, 2), 20, 0xb8ec595e533601410c4490e1⟩,
  ⟨(36505, 19058, 5), 20, 0xb8ec595e5584904916d40541⟩,
  ⟨(36505, 31727, 0), 20, 0xb50d0a1a16a5a7790e278984⟩,
  ⟨(36595, 33764, 6), 19, 0x3430111e25b56d21da44b501⟩,
  ⟨(36912, 2252, 10), 19, 0x1da378da77982d42a092360a⟩,
  ⟨(36950, 16126, 10), 20, 0x3b46f1b4ef0916d0a427684c4⟩,
  ⟨(37080, 10507, 7), 20, 0x3b46f1c14f3052d3353022827⟩,
  ⟨(37080, 16119, 5), 20, 0xacb1114e033564404c159101⟩,
  ⟨(37080, 16119, 10), 20, 0x6808f534e5411215852d5b48a⟩,
  ⟨(37080, 26229, 8), 20, 0x38de53b491699a86860668521⟩,
  ⟨(37297, 31689, 0), 20, 0xc04f1b405818888214d484cd⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group28_checked : depthFiveAPCQIRepairWordsCase3Group28.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group29 : List CosetSolutionWord := [
  ⟨(37297, 31689, 4), 19, 0x60278da02c0c4440d04356d⟩,
  ⟨(37297, 31689, 7), 19, 0x60278da02c0c444164404cd⟩,
  ⟨(37297, 31689, 8), 19, 0x60278da02c16d410c44b56d⟩,
  ⟨(37297, 31689, 10), 20, 0xc04f1b405818890ae07584cd⟩,
  ⟨(37337, 15982, 10), 20, 0xacaf140056ac2482da86ae06⟩,
  ⟨(37396, 26327, 0), 20, 0x38de53c0313c0ed310ed3060a⟩,
  ⟨(37396, 26327, 7), 19, 0x1c6f29da47a48a235302348a⟩,
  ⟨(37396, 26327, 8), 20, 0x38de53c0316995032c30491a7⟩,
  ⟨(37396, 32229, 0), 20, 0x71a09204d00a1a13b80703cc4⟩,
  ⟨(37410, 26733, 9), 19, 0x48b695e50a02a0ada140561⟩,
  ⟨(37410, 26733, 10), 19, 0x48b695e50ae092208709830⟩,
  ⟨(37563, 19004, 4), 20, 0x69c43381e5699a70911021c8b⟩,
  ⟨(37723, 4448, 3), 19, 0x1da378e0a7ada45b52d8220b⟩,
  ⟨(37895, 2144, 3), 19, 0x6060a04f0352d090f05c029⟩,
  ⟨(37895, 3487, 11), 20, 0xc0c1409e03c02a09dab09828⟩,
  ⟨(37895, 14056, 2), 20, 0x38de53b4916a5aa810ca23490⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group29_checked : depthFiveAPCQIRepairWordsCase3Group29.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group30 : List CosetSolutionWord := [
  ⟨(37895, 16413, 8), 17, 0x4591a6685500a44f11e0d⟩,
  ⟨(38010, 19004, 5), 17, 0xd386245308a381407110d⟩,
  ⟨(38073, 4063, 0), 19, 0x1da378e0a78544311216a42b⟩,
  ⟨(38109, 24739, 11), 20, 0x3b46f1c14f6860821daa8188d⟩,
  ⟨(38858, 9071, 5), 20, 0x3b46f1c14f311244b55059141⟩,
  ⟨(39260, 6573, 11), 20, 0x4b510691415351013c1009e01⟩,
  ⟨(39415, 6005, 11), 20, 0x6808f3c0e22182d53564304d0⟩,
  ⟨(39668, 4765, 7), 20, 0x3b46f1b4f1685648208982826⟩,
  ⟨(39793, 9032, 1), 20, 0x69c43381e5591a7221a7810c4⟩,
  ⟨(39796, 1512, 8), 20, 0x38de5691a77b56d511a46ac2a⟩,
  ⟨(39860, 40129, 3), 19, 0x48b695e5691a181a0922dab⟩,
  ⟨(39949, 18917, 1), 19, 0x6086984f11da721a0a2242d⟩,
  ⟨(39949, 18917, 10), 20, 0x38de53b48f490e16a02d81827⟩,
  ⟨(39949, 23959, 4), 20, 0x3b46f1c14f32a06690cd334cd⟩,
  ⟨(39949, 23959, 6), 20, 0x3b46f1c14f4356482da74916d⟩,
  ⟨(39949, 23959, 11), 19, 0x1da378e0a7a1ab240c43116d⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group30_checked : depthFiveAPCQIRepairWordsCase3Group30.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group31 : List CosetSolutionWord := [
  ⟨(40012, 16980, 11), 20, 0xc0c1409e26a48b81a01829b0⟩,
  ⟨(40017, 11010, 5), 19, 0x1c6f29da479824684cd82c8b⟩,
  ⟨(40017, 11010, 9), 20, 0x38de53b48f3048d099b0429a6⟩,
  ⟨(40080, 31713, 8), 20, 0xacac0b9e5312070c12440609⟩,
  ⟨(40133, 24438, 6), 20, 0x38de53b48f32a06220280c170⟩,
  ⟨(40133, 24438, 11), 20, 0x3b46f1c14f304e16ac8d82c27⟩,
  ⟨(40201, 5835, 2), 17, 0x43b56134161581c25c089⟩,
  ⟨(40201, 7825, 5), 19, 0x48b695e50a6070ae044b427⟩,
  ⟨(40217, 10941, 7), 19, 0x1da50a86711e033c4aa7960c⟩,
  ⟨(40217, 34090, 3), 19, 0x1da378da77850d09d2134030⟩,
  ⟨(40217, 34154, 3), 20, 0x3b46f1b4ef436066a1a968488⟩,
  ⟨(40308, 19418, 10), 20, 0x38de53b48f490e16a02d81828⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group31_checked : depthFiveAPCQIRepairWordsCase3Group31.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Part3 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase3Group24 ++
  depthFiveAPCQIRepairWordsCase3Group25 ++
  depthFiveAPCQIRepairWordsCase3Group26 ++
  depthFiveAPCQIRepairWordsCase3Group27 ++
  depthFiveAPCQIRepairWordsCase3Group28 ++
  depthFiveAPCQIRepairWordsCase3Group29 ++
  depthFiveAPCQIRepairWordsCase3Group30 ++
  depthFiveAPCQIRepairWordsCase3Group31

theorem depthFiveAPCQIRepairWordsCase3Part3_checked : depthFiveAPCQIRepairWordsCase3Part3.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase3Part3,
    depthFiveAPCQIRepairWordsCase3Group24_checked,
    depthFiveAPCQIRepairWordsCase3Group25_checked,
    depthFiveAPCQIRepairWordsCase3Group26_checked,
    depthFiveAPCQIRepairWordsCase3Group27_checked,
    depthFiveAPCQIRepairWordsCase3Group28_checked,
    depthFiveAPCQIRepairWordsCase3Group29_checked,
    depthFiveAPCQIRepairWordsCase3Group30_checked,
    depthFiveAPCQIRepairWordsCase3Group31_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
