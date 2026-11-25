module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase1Group24 : List CosetSolutionWord := [
  ⟨(29385, 16175, 6), 20, 0x5ba0780dc3785a74856d33606⟩,
  ⟨(29436, 32151, 3), 19, 0x342a83564440ed1c481694cd⟩,
  ⟨(29447, 15633, 1), 20, 0x61d84809e06852149161405a9⟩,
  ⟨(29447, 24262, 4), 20, 0x61d84809e04415022c296ac8b⟩,
  ⟨(30091, 19715, 7), 20, 0x4914c2bc6c092066a5a1684c1⟩,
  ⟨(30091, 24474, 7), 18, 0xc1534815b4c46bd45314ce⟩,
  ⟨(30091, 24474, 8), 20, 0x39130011c2584ca0c0cd41170⟩,
  ⟨(30457, 6973, 5), 20, 0x3b54f495e5385215c12d5402b⟩,
  ⟨(30481, 24158, 9), 19, 0x348b695e550504822060c164⟩,
  ⟨(30677, 31713, 6), 20, 0x39130011c03920482a0809da8⟩,
  ⟨(31104, 22188, 0), 20, 0x61d8b695e3335702402b234f0⟩,
  ⟨(31297, 2560, 5), 19, 0x30ec5b4af19d50411015c02b⟩,
  ⟨(31344, 24225, 9), 20, 0x6440c881e05c0ed4050d5b4cd⟩,
  ⟨(31344, 24230, 4), 19, 0x348b695e3305504c0898048a⟩,
  ⟨(31344, 24230, 10), 19, 0x348b695e3434e15c0898048a⟩,
  ⟨(31344, 39267, 10), 20, 0x3240e1182e30544491a98202a⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group24_checked : depthFiveAPCQIRepairWordsCase1Group24.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group25 : List CosetSolutionWord := [
  ⟨(31358, 20276, 11), 20, 0x3b54f495e5405aa6a60969104⟩,
  ⟨(31497, 37656, 2), 19, 0x1daa7a4af2b4c44354482607⟩,
  ⟨(31497, 37656, 3), 19, 0x1daa7a4af2b56d3402909970⟩,
  ⟨(31497, 37656, 9), 19, 0x1daa7a4af2b4c4434e16a5aa⟩,
  ⟨(31593, 38625, 1), 20, 0x282c09e0c09de7814ef3c5a9⟩,
  ⟨(31593, 38625, 10), 20, 0x3b54f495e35b5046c0c1691aa⟩,
  ⟨(31936, 1215, 0), 20, 0x6c10d309e082c305b524434cd⟩,
  ⟨(32273, 20670, 1), 20, 0x3240e1182c310cd225ab21887⟩,
  ⟨(32314, 26274, 4), 20, 0x3b54f495e3820905853050570⟩,
  ⟨(32555, 39739, 7), 20, 0x6ada9809e24060469c896a024⟩,
  ⟨(32555, 39739, 8), 20, 0x69888809e24060469c880a424⟩,
  ⟨(32555, 39739, 9), 20, 0x69888809e24b43021e086a024⟩,
  ⟨(32583, 5229, 11), 19, 0x1c898008e11a015050482486⟩,
  ⟨(32583, 15956, 5), 18, 0x1ab0a9a66ac8181c6e1a60e⟩,
  ⟨(32822, 30704, 2), 20, 0x3240e1182e3412d805a86a607⟩,
  ⟨(32822, 34310, 3), 20, 0x61d84809e24c0c45b60182888⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group25_checked : depthFiveAPCQIRepairWordsCase1Group25.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group26 : List CosetSolutionWord := [
  ⟨(32926, 28886, 3), 20, 0x4240e1202e385a6534c1810e4⟩,
  ⟨(33245, 34497, 6), 20, 0x6c0c1409e2385a8690c132e09⟩,
  ⟨(33253, 34024, 0), 20, 0x4240e1202c406066a88821828⟩,
  ⟨(33253, 34024, 1), 20, 0x4240e1202c406080aa0b69a09⟩,
  ⟨(33253, 34024, 2), 20, 0x4240e1202c4060b09e0882c28⟩,
  ⟨(33253, 34024, 4), 20, 0x4240e1202c4060809dab82c28⟩,
  ⟨(33253, 34024, 11), 20, 0x4240e1202c4060669c2969a09⟩,
  ⟨(33468, 38817, 5), 20, 0x6c0c1409e26a5a44c0876c0c1⟩,
  ⟨(33774, 3550, 1), 20, 0x69888809e2310e12410123524⟩,
  ⟨(34058, 28256, 3), 19, 0x1daa7a4af1988d8202d3c086⟩,
  ⟨(34065, 2151, 2), 20, 0x6c10d309e082e045057022c2d⟩,
  ⟨(34113, 20287, 0), 20, 0x4240e1202c4060621e09225a8⟩,
  ⟨(34113, 21870, 1), 19, 0x35486a02d0c144409e401e04⟩,
  ⟨(34145, 11545, 11), 20, 0x3240e1182e819a9810c448489⟩,
  ⟨(34145, 23921, 1), 20, 0x61d8b695e3818905050149170⟩,
  ⟨(34145, 23921, 4), 20, 0x61d8b695e3818905052d41170⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group26_checked : depthFiveAPCQIRepairWordsCase1Group26.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group27 : List CosetSolutionWord := [
  ⟨(34145, 23921, 9), 20, 0x6c0513a9a569170434c149170⟩,
  ⟨(34202, 34281, 0), 20, 0x3b54f495e569828811505910a⟩,
  ⟨(34202, 34281, 1), 19, 0x1daa7a4af2b570411aa22dab⟩,
  ⟨(34202, 34281, 2), 20, 0x3b54f495e5698290c1415c0e9⟩,
  ⟨(34202, 34281, 5), 20, 0x3b54f495e56982882a070a426⟩,
  ⟨(34204, 5407, 4), 19, 0x1c898008e11da66c088099b0⟩,
  ⟨(34332, 28435, 11), 20, 0x4914c2bc6e391a681c2b6c02b⟩,
  ⟨(34712, 27474, 5), 20, 0x6c10d309e0385a709101534d0⟩,
  ⟨(34712, 27474, 6), 20, 0x61d8b695e33912d5860a6ac2d⟩,
  ⟨(34712, 38260, 5), 20, 0x4240e1202c4c02669c903112d⟩,
  ⟨(34712, 38260, 7), 20, 0x3240e1182c0b564485a869c89⟩,
  ⟨(34712, 38260, 8), 20, 0x3240e1182c0b4d04b48821e08⟩,
  ⟨(34871, 16463, 10), 20, 0x4240e1202e53521686080ac27⟩,
  ⟨(34905, 27748, 0), 19, 0x36086984f110ed3054d34026⟩,
  ⟨(34905, 27748, 7), 19, 0x36086984f110e46a20a2242b⟩,
  ⟨(35024, 8030, 3), 20, 0x3240e1182c3348d0b50441164⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group27_checked : depthFiveAPCQIRepairWordsCase1Group27.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group28 : List CosetSolutionWord := [
  ⟨(35300, 32888, 9), 20, 0x61d84809e0411700ac8a805a4⟩,
  ⟨(35808, 32400, 5), 19, 0x26076a1a4410cd409e41342d⟩,
  ⟨(36307, 492, 0), 20, 0x6c10d309e0511a8241090adb0⟩,
  ⟨(36479, 5506, 6), 20, 0x61d8b695e553428692014354d⟩,
  ⟨(36505, 18991, 9), 19, 0x30ec595e53402722c860b50a⟩,
  ⟨(36505, 19058, 2), 19, 0x30ec595e533601410c4490e1⟩,
  ⟨(36505, 19058, 5), 19, 0x30ec595e5584904916d40541⟩,
  ⟨(36505, 31727, 0), 19, 0x448d889e2491a8818305b530⟩,
  ⟨(36595, 33764, 6), 19, 0x30ec809e0824890b4ed44124⟩,
  ⟨(36912, 2252, 10), 20, 0x61d84809e2591a74c10d8208d⟩,
  ⟨(36950, 16126, 10), 20, 0x61d8b695e30a48d58530221a9⟩,
  ⟨(37080, 10507, 7), 20, 0x4914c2bc6e340890b50d405aa⟩,
  ⟨(37080, 16119, 5), 20, 0x3c03038de544090220860a5a9⟩,
  ⟨(37080, 16119, 10), 20, 0x3c03038de544090226066a1a9⟩,
  ⟨(37080, 26229, 8), 20, 0x3b54f495e5440c48060b0a488⟩,
  ⟨(37297, 31689, 0), 20, 0x61d84809e23116132da133430⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group28_checked : depthFiveAPCQIRepairWordsCase1Group28.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group29 : List CosetSolutionWord := [
  ⟨(37297, 31689, 4), 20, 0x61d84809e23110a81da133430⟩,
  ⟨(37297, 31689, 7), 20, 0x61d84809e25b50a2288d5b430⟩,
  ⟨(37297, 31689, 8), 19, 0x30ec2404f12dab81da133430⟩,
  ⟨(37297, 31689, 10), 20, 0x61d84809e231161506074b430⟩,
  ⟨(37337, 15982, 10), 20, 0x3240e1182e3412481e080c161⟩,
  ⟨(37396, 26327, 0), 20, 0x5b4260a4868342b01e07789aa⟩,
  ⟨(37396, 26327, 7), 20, 0x6916d2bc256a0882355044110⟩,
  ⟨(37396, 26327, 8), 20, 0x3b54f495e5440c48060b0a486⟩,
  ⟨(37396, 32229, 0), 20, 0x4914c2bc6e340876a4886a424⟩,
  ⟨(37410, 26733, 9), 19, 0x348b695e50a02a0ada140561⟩,
  ⟨(37410, 26733, 10), 19, 0x348b695e50ae092208709830⟩,
  ⟨(37563, 19004, 4), 20, 0x39130011c06850d805505c08d⟩,
  ⟨(37723, 4448, 3), 19, 0x286d0a8a72b427838706a429⟩,
  ⟨(37895, 2144, 3), 19, 0x36060a04f0352d090f05c029⟩,
  ⟨(37895, 3487, 11), 20, 0x61d84595e56850d335045060b⟩,
  ⟨(37895, 14056, 2), 20, 0x3b48a7a4af1ac246a5ab21c2d⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group29_checked : depthFiveAPCQIRepairWordsCase1Group29.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group30 : List CosetSolutionWord := [
  ⟨(37895, 16413, 8), 18, 0xe141170385043c00f11e0d⟩,
  ⟨(38010, 19004, 5), 18, 0xe161c9053c8a381407110d⟩,
  ⟨(38073, 4063, 0), 19, 0x36060a04f11c2d434860a888⟩,
  ⟨(38109, 24739, 11), 19, 0x212070901625a1805044914d⟩,
  ⟨(38858, 9071, 5), 20, 0x5b0ed2bc6c821a6091a96a427⟩,
  ⟨(39260, 6573, 11), 20, 0x3b54f495e3441612182d590cd⟩,
  ⟨(39415, 6005, 11), 20, 0x3b54f495e33a60121a016a9a7⟩,
  ⟨(39668, 4765, 7), 19, 0x35657814229a0b2202622486⟩,
  ⟨(39793, 9032, 1), 20, 0x3b54f495e5486018117054101⟩,
  ⟨(39796, 1512, 8), 20, 0x5b0ed2bc6e4c1644402a09124⟩,
  ⟨(39860, 40129, 3), 19, 0x348b695e5691a181a0922dab⟩,
  ⟨(39949, 18917, 1), 19, 0x36086984f11da721a0a2242d⟩,
  ⟨(39949, 18917, 10), 20, 0x61d8b695e3391015c08722da4⟩,
  ⟨(39949, 23959, 4), 20, 0x3240e1182c0b564440280aa09⟩,
  ⟨(39949, 23959, 6), 20, 0x3240e1182c0b4d04b4868282b⟩,
  ⟨(39949, 23959, 11), 20, 0x61d84809e0410d0490c434086⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group30_checked : depthFiveAPCQIRepairWordsCase1Group30.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group31 : List CosetSolutionWord := [
  ⟨(40012, 16980, 11), 20, 0x6c0c1409e26a48b81a01829b0⟩,
  ⟨(40017, 11010, 5), 20, 0x4914c2bc6e090d0540cd5c12d⟩,
  ⟨(40017, 11010, 9), 20, 0x4914c2bc6e091643856d3050d⟩,
  ⟨(40080, 31713, 8), 20, 0x6acac0b9e5312070c12440609⟩,
  ⟨(40133, 24438, 6), 19, 0x1165784a93b4ee0b0ee0b027⟩,
  ⟨(40133, 24438, 11), 20, 0x6acac0b9e50a0890b52158524⟩,
  ⟨(40201, 5835, 2), 19, 0x10cd411046a604381c25c089⟩,
  ⟨(40201, 7825, 5), 19, 0x348b695e50a6070ae044b427⟩,
  ⟨(40217, 10941, 7), 19, 0x1920708c1641504920869da4⟩,
  ⟨(40217, 34090, 3), 20, 0x3240e1182c3348d0b5044c170⟩,
  ⟨(40217, 34154, 3), 20, 0x3240e1182c3348d0c121440cd⟩,
  ⟨(40308, 19418, 10), 19, 0x36086984f110ed440e14348b⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group31_checked : depthFiveAPCQIRepairWordsCase1Group31.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Part3 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase1Group24 ++
  depthFiveAPCQIRepairWordsCase1Group25 ++
  depthFiveAPCQIRepairWordsCase1Group26 ++
  depthFiveAPCQIRepairWordsCase1Group27 ++
  depthFiveAPCQIRepairWordsCase1Group28 ++
  depthFiveAPCQIRepairWordsCase1Group29 ++
  depthFiveAPCQIRepairWordsCase1Group30 ++
  depthFiveAPCQIRepairWordsCase1Group31

theorem depthFiveAPCQIRepairWordsCase1Part3_checked : depthFiveAPCQIRepairWordsCase1Part3.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase1Part3,
    depthFiveAPCQIRepairWordsCase1Group24_checked,
    depthFiveAPCQIRepairWordsCase1Group25_checked,
    depthFiveAPCQIRepairWordsCase1Group26_checked,
    depthFiveAPCQIRepairWordsCase1Group27_checked,
    depthFiveAPCQIRepairWordsCase1Group28_checked,
    depthFiveAPCQIRepairWordsCase1Group29_checked,
    depthFiveAPCQIRepairWordsCase1Group30_checked,
    depthFiveAPCQIRepairWordsCase1Group31_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
