module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase4Group16 : List CosetSolutionWord := [
  ⟨(19641, 26334, 11), 19, 0x9e781c11405012248d304e4⟩,
  ⟨(19641, 38638, 6), 19, 0x2088809e240570405a46a089⟩,
  ⟨(19759, 5897, 4), 19, 0x9e781c0f2260709830485a1⟩,
  ⟨(19928, 26129, 4), 16, 0x13cf038221411aa6a427⟩,
  ⟨(20023, 29692, 0), 20, 0x4417040de5434270b524405a4⟩,
  ⟨(20100, 9649, 1), 19, 0x2e066ac813b4882312270910⟩,
  ⟨(20219, 19001, 8), 20, 0x3916d2bc25685a96a08709a0b⟩,
  ⟨(20270, 6004, 1), 20, 0x3c0c1409e23b6016a60b0a88d⟩,
  ⟨(20270, 24243, 2), 20, 0x3c04f1b403440cd505043120a⟩,
  ⟨(20587, 28814, 9), 19, 0x9e781c116853009c280c144⟩,
  ⟨(20587, 38991, 9), 18, 0x6f5086f0454181d5123ceb⟩,
  ⟨(20604, 1364, 8), 20, 0x2456f29de8184f0434e480609⟩,
  ⟨(20663, 27866, 3), 19, 0x1e060a04f11e0724110405a9⟩,
  ⟨(20663, 27866, 6), 20, 0x3c0c1409e06a02d50550485a9⟩,
  ⟨(20663, 27866, 7), 19, 0x1e060a04f0356d090c16a88b⟩,
  ⟨(21294, 17993, 11), 20, 0x3acaf03405334eb82e0433601⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group16_checked : depthFiveAPCQIRepairWordsCase4Group16.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group17 : List CosetSolutionWord := [
  ⟨(21396, 5378, 5), 20, 0x4402d581e05b4d00ada86a829⟩,
  ⟨(21984, 21494, 6), 18, 0xeb2bc0710da8219a80adab⟩,
  ⟨(22087, 36377, 5), 20, 0x3bd038ade50b60a6982448501⟩,
  ⟨(22087, 36377, 11), 20, 0x20aa199c28048721a0969d61⟩,
  ⟨(22087, 36495, 0), 19, 0x2c87801e05b4e9684c444024⟩,
  ⟨(22087, 36495, 1), 19, 0x2c87801e03a60b6856d4c024⟩,
  ⟨(22137, 21078, 3), 20, 0x3916d2bc25404cd8110d4114d⟩,
  ⟨(22137, 21078, 11), 20, 0x3bd038ade5440c45c12169209⟩,
  ⟨(22280, 4034, 3), 20, 0x32da6695e33b4d021c8809206⟩,
  ⟨(22280, 27256, 0), 19, 0x9e781c114b4f0099a480504⟩,
  ⟨(23124, 8235, 10), 18, 0x4f3c0e0791105056d54161⟩,
  ⟨(23124, 8483, 10), 20, 0x3c10d309e221886241445c161⟩,
  ⟨(23124, 13418, 10), 20, 0x3acaf0404330564434286a087⟩,
  ⟨(23124, 13835, 3), 18, 0xe92a8b10a8476820781142⟩,
  ⟨(23124, 22167, 6), 19, 0x1d2119cae808f01287003545⟩,
  ⟨(23471, 4561, 5), 20, 0x3c11058de55c0244352169c27⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group17_checked : depthFiveAPCQIRepairWordsCase4Group17.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group18 : List CosetSolutionWord := [
  ⟨(23628, 383, 6), 20, 0x3acb100d42584f0484e1825a8⟩,
  ⟨(23664, 8437, 8), 19, 0x9e781c0f218903c12d44109⟩,
  ⟨(23758, 18349, 6), 20, 0x20aa199c2685b03a4870a030⟩,
  ⟨(23819, 11673, 3), 19, 0x10550cce111b04352442604⟩,
  ⟨(23823, 14160, 6), 19, 0x1e086984f0213022204440f0⟩,
  ⟨(23823, 36253, 0), 20, 0x20aa199c06c12482c90534e4⟩,
  ⟨(23823, 36253, 6), 20, 0x20aa199c26a20b21c2b0c10d⟩,
  ⟨(23823, 36253, 7), 20, 0x3c11058de50c14158490099aa⟩,
  ⟨(23823, 36253, 11), 19, 0x9e781c1121890534c168606⟩,
  ⟨(23870, 13927, 5), 19, 0x9e781c11591012208622a04⟩,
  ⟨(24134, 21560, 1), 20, 0x20aa199c0385a14c11024029⟩,
  ⟨(24139, 6213, 4), 19, 0x9e781c110a14481c30584f0⟩,
  ⟨(24503, 7853, 11), 19, 0x220b8206f284c1685a709208⟩,
  ⟨(24559, 38629, 2), 20, 0x3acac0b9e55b48a6850440608⟩,
  ⟨(24559, 38629, 9), 20, 0x3acac0b9e53120a235214c089⟩,
  ⟨(24568, 664, 0), 19, 0x2088809e2404c4818266ada4⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group18_checked : depthFiveAPCQIRepairWordsCase4Group18.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group19 : List CosetSolutionWord := [
  ⟨(24568, 664, 1), 18, 0x4f3c0e08a8262414d590ed⟩,
  ⟨(24568, 664, 5), 19, 0x2088809e24b4d00ac266ada4⟩,
  ⟨(24582, 37805, 9), 20, 0x3bd038ade35c02721c2d411a7⟩,
  ⟨(24694, 18004, 4), 20, 0x3c0c1409e2540c122c304c121⟩,
  ⟨(24887, 23055, 2), 19, 0x10550cce03424699503350d⟩,
  ⟨(25020, 9558, 6), 20, 0x4417040de5825a8222060c150⟩,
  ⟨(25020, 39359, 3), 20, 0x4417040de3691a60adb009c2a⟩,
  ⟨(25031, 24444, 9), 20, 0x4417040de509da46ada721e0b⟩,
  ⟨(25087, 16458, 1), 19, 0x9e781c110a42a6860143550⟩,
  ⟨(25116, 7633, 1), 19, 0x2088809e24060469c896a5b0⟩,
  ⟨(25116, 7633, 8), 20, 0x3ada9809e24b43021e086a5b0⟩,
  ⟨(25116, 19602, 11), 20, 0x4402b681e021d6d21e0158609⟩,
  ⟨(25161, 38511, 5), 20, 0x3c04f1b4058188881a086a141⟩,
  ⟨(25161, 38511, 10), 19, 0x1e0278da02c16d4116d48561⟩,
  ⟨(25195, 18986, 9), 20, 0x3c04f2c005304d051121490e1⟩,
  ⟨(25236, 7896, 0), 20, 0x4402b681e0810cd38530090d0⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group19_checked : depthFiveAPCQIRepairWordsCase4Group19.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group20 : List CosetSolutionWord := [
  ⟨(25236, 7896, 1), 20, 0x3c0c1409e06a82b21a01225a1⟩,
  ⟨(25236, 7896, 2), 20, 0x20aa199c230487684c1305a7⟩,
  ⟨(25236, 7896, 8), 20, 0x3c11058de5535043052d43489⟩,
  ⟨(25236, 7896, 11), 20, 0x3c0c1409e06a8268182d821a1⟩,
  ⟨(25333, 17734, 6), 19, 0x10e4534cd590cd08dc5441aa⟩,
  ⟨(25345, 5886, 1), 20, 0x3c11058de381e014b4d009e04⟩,
  ⟨(25780, 2771, 8), 20, 0x3c10d309e22202a0ae01440cd⟩,
  ⟨(25780, 10019, 6), 20, 0x4402d581e231101334e430604⟩,
  ⟨(25780, 10019, 7), 20, 0x4402d581e23112d5b4e430604⟩,
  ⟨(25780, 14529, 8), 18, 0x4f3c0e0790c43c1013856d⟩,
  ⟨(25780, 22810, 2), 19, 0x402d501e23b56d3402b09206⟩,
  ⟨(25812, 9442, 8), 19, 0x2088809e24b4cd4c0860ac27⟩,
  ⟨(25812, 16353, 2), 20, 0x3c0c1409e26a5a45b60a6912d⟩,
  ⟨(25949, 32012, 0), 20, 0x3acb1114e25c104306076a027⟩,
  ⟨(25957, 20301, 0), 20, 0x3bd038ade381a080b4870b50d⟩,
  ⟨(26155, 23435, 0), 20, 0x44124309c0441415c02624090⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group20_checked : depthFiveAPCQIRepairWordsCase4Group20.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group21 : List CosetSolutionWord := [
  ⟨(26155, 23435, 2), 20, 0x605903a58150da13a84a240ec⟩,
  ⟨(26188, 18555, 5), 19, 0x1c8b695e50ae0682a090a08d⟩,
  ⟨(26341, 7488, 7), 20, 0x3c051114e55352d3054d41170⟩,
  ⟨(26380, 35075, 7), 20, 0x3c04f2a805335303352d09941⟩,
  ⟨(26429, 18467, 2), 19, 0x9e781c1122da1506016a1ab⟩,
  ⟨(26437, 38529, 1), 19, 0x9e781c0f6912181da96a48d⟩,
  ⟨(26591, 1733, 3), 20, 0x3c0c1409e2310c43350d51161⟩,
  ⟨(26789, 1687, 2), 20, 0x20aa199c03b5300913022c86⟩,
  ⟨(26789, 29152, 5), 19, 0x9e781c0f226070ae044c030⟩,
  ⟨(26819, 32313, 1), 19, 0x9e781c114052d826043354d⟩,
  ⟨(26819, 32313, 5), 19, 0x2c87801e2225a90b550311a9⟩,
  ⟨(26819, 32313, 9), 19, 0x2c87801e2225a8804e1591a9⟩,
  ⟨(26956, 16073, 0), 20, 0x4417040de350607225ab685b0⟩,
  ⟨(27085, 32210, 4), 20, 0x3c05100d434c12d504cd2182a⟩,
  ⟨(27389, 17844, 6), 20, 0x3c10d309e24350d0a88982026⟩,
  ⟨(27389, 19295, 3), 20, 0x3c04f1b4058188909d2d44170⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group21_checked : depthFiveAPCQIRepairWordsCase4Group21.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group22 : List CosetSolutionWord := [
  ⟨(27389, 19295, 4), 19, 0x1e0278da02c0c4484c14c170⟩,
  ⟨(27389, 19295, 7), 20, 0x3c04f1b4058188653561410d0⟩,
  ⟨(27389, 19295, 11), 20, 0x3c04f1b405818890ae0654170⟩,
  ⟨(27635, 19004, 11), 20, 0x3acac0b9e53120a23521411a9⟩,
  ⟨(27639, 13928, 3), 19, 0x2088809e2310e12412d81130⟩,
  ⟨(27639, 18991, 4), 20, 0x3c0c1409e06a8286a02d0988d⟩,
  ⟨(27821, 24035, 5), 20, 0x834d0386080ae0b13ca778c09⟩,
  ⟨(27922, 10651, 1), 20, 0x13cf0381af09890391ab22c24⟩,
  ⟨(27922, 10651, 3), 19, 0x11702408b4056d389e259206⟩,
  ⟨(28041, 404, 0), 18, 0x1643c00f018866856d411b0⟩,
  ⟨(28041, 404, 1), 20, 0x3acaf11c43819a881c266a5a7⟩,
  ⟨(28041, 8971, 4), 20, 0x20aa199c28048721a0969950⟩,
  ⟨(28041, 8971, 7), 20, 0x20aa199c23854d0912444110⟩,
  ⟨(28041, 8971, 9), 19, 0x10550cce140245056149130⟩,
  ⟨(28129, 16160, 0), 20, 0x3c10d309e038606511a76ae01⟩,
  ⟨(28157, 33546, 2), 20, 0x3bd038ade53860a821a14912d⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group22_checked : depthFiveAPCQIRepairWordsCase4Group22.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group23 : List CosetSolutionWord := [
  ⟨(28418, 40285, 8), 19, 0x9e781c1122e0650489099aa⟩,
  ⟨(28445, 31713, 1), 19, 0x4144692216a9a770d4578510⟩,
  ⟨(28445, 31713, 8), 19, 0x34ee204ec391c47820078510⟩,
  ⟨(28493, 33680, 8), 19, 0x1e0278e02198266aa04584c4⟩,
  ⟨(28564, 22558, 7), 20, 0x3c04f1c00534144441414910d⟩,
  ⟨(28810, 31880, 1), 19, 0x1e086984f11da7225a709890⟩,
  ⟨(28810, 31880, 10), 19, 0x1e086984f11da721a070a490⟩,
  ⟨(28810, 32663, 1), 19, 0x1e060a04f118244b52134141⟩,
  ⟨(28810, 32663, 5), 20, 0x3c0c1409e2304896a20921e0a⟩,
  ⟨(28810, 32663, 7), 19, 0x1e060a04f12db04410d5c141⟩,
  ⟨(28810, 32663, 11), 20, 0x3c0c1409e2304865112d5c141⟩,
  ⟨(28955, 31784, 10), 19, 0x1e086984f110ed441444402b⟩,
  ⟨(29000, 863, 0), 19, 0x20882404f1260a09a0982c30⟩,
  ⟨(29266, 31878, 1), 19, 0x1e086984f111505b48709890⟩,
  ⟨(29266, 31878, 7), 19, 0x1e086984f134f00a0303c0c4⟩,
  ⟨(29385, 16175, 1), 20, 0x5bcf1395e580504441504b52d⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group23_checked : depthFiveAPCQIRepairWordsCase4Group23.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Part2 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase4Group16 ++
  depthFiveAPCQIRepairWordsCase4Group17 ++
  depthFiveAPCQIRepairWordsCase4Group18 ++
  depthFiveAPCQIRepairWordsCase4Group19 ++
  depthFiveAPCQIRepairWordsCase4Group20 ++
  depthFiveAPCQIRepairWordsCase4Group21 ++
  depthFiveAPCQIRepairWordsCase4Group22 ++
  depthFiveAPCQIRepairWordsCase4Group23

theorem depthFiveAPCQIRepairWordsCase4Part2_checked : depthFiveAPCQIRepairWordsCase4Part2.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase4Part2,
    depthFiveAPCQIRepairWordsCase4Group16_checked,
    depthFiveAPCQIRepairWordsCase4Group17_checked,
    depthFiveAPCQIRepairWordsCase4Group18_checked,
    depthFiveAPCQIRepairWordsCase4Group19_checked,
    depthFiveAPCQIRepairWordsCase4Group20_checked,
    depthFiveAPCQIRepairWordsCase4Group21_checked,
    depthFiveAPCQIRepairWordsCase4Group22_checked,
    depthFiveAPCQIRepairWordsCase4Group23_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
