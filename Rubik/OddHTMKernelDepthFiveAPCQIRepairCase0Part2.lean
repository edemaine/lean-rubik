module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase0Group16 : List CosetSolutionWord := [
  ⟨(19641, 26334, 11), 19, 0x402b681e022c86821a60c124⟩,
  ⟨(19641, 38638, 6), 18, 0x88809e240570405a46a089⟩,
  ⟨(19759, 5897, 4), 19, 0x4124309c0585043342431130⟩,
  ⟨(19928, 26129, 4), 19, 0x402b681e0220290c1015b4c1⟩,
  ⟨(20023, 29692, 0), 19, 0x417040de5434270b524405a4⟩,
  ⟨(20100, 9649, 1), 20, 0x82e081bc2543430235045408a⟩,
  ⟨(20219, 19001, 8), 20, 0x4116d2bc25685a96a08709a0b⟩,
  ⟨(20270, 6004, 1), 20, 0x440c1409e23b6016a60b0a88d⟩,
  ⟨(20270, 24243, 2), 20, 0x4404f1b403440cd505043120a⟩,
  ⟨(20587, 28814, 9), 19, 0x1104595e35c1614056430608⟩,
  ⟨(20587, 38991, 9), 20, 0x4808e1182c21c305c08b6c089⟩,
  ⟨(20604, 1364, 8), 20, 0x5960881a25684e1819a8591a8⟩,
  ⟨(20663, 27866, 3), 19, 0x417040de5511443352123607⟩,
  ⟨(20663, 27866, 6), 20, 0x440c1409e06a02d50550485a9⟩,
  ⟨(20663, 27866, 7), 19, 0x22060a04f0356d090c16a88b⟩,
  ⟨(21294, 17993, 11), 20, 0x42caf03405334eb82e0433601⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group16_checked : depthFiveAPCQIRepairWordsCase0Group16.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group17 : List CosetSolutionWord := [
  ⟨(21396, 5378, 5), 19, 0x402d581e05b4d00ada86a829⟩,
  ⟨(21984, 21494, 6), 18, 0x10b2bc0710da8219a80adab⟩,
  ⟨(22087, 36377, 5), 20, 0x43d038ade50b60a6982448501⟩,
  ⟨(22087, 36377, 11), 20, 0xada66a8816a1a81bcab0c161⟩,
  ⟨(22087, 36495, 0), 19, 0x417040de54850d585502202a⟩,
  ⟨(22087, 36495, 1), 19, 0x417040de5485243114d0a087⟩,
  ⟨(22137, 21078, 3), 20, 0x4116d2bc25404cd8110d4114d⟩,
  ⟨(22137, 21078, 11), 20, 0x43d038ade5440c45c12169209⟩,
  ⟨(22280, 4034, 3), 19, 0x417040de5824305051022da7⟩,
  ⟨(22280, 27256, 0), 20, 0x309e781c114b4f0099a480504⟩,
  ⟨(23124, 8235, 10), 19, 0x184f3c0e0791105056d54161⟩,
  ⟨(23124, 8483, 10), 20, 0x4410d309e221886241445c161⟩,
  ⟨(23124, 13418, 10), 20, 0x42caf0404330564434286a087⟩,
  ⟨(23124, 13835, 3), 18, 0x1092a8b10a8476820781142⟩,
  ⟨(23124, 22167, 6), 19, 0x402d581e231101334e45c08d⟩,
  ⟨(23471, 4561, 5), 20, 0x4411058de55c0244352169c27⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group17_checked : depthFiveAPCQIRepairWordsCase0Group17.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group18 : List CosetSolutionWord := [
  ⟨(23628, 383, 6), 20, 0x42cb100d42584f0484e1825a8⟩,
  ⟨(23664, 8437, 8), 20, 0x309e781c0f218903c12d44109⟩,
  ⟨(23758, 18349, 6), 20, 0x8a162489eb689a1689b03a890⟩,
  ⟨(23819, 11673, 3), 19, 0x2cb0440d1185a66988d484e9⟩,
  ⟨(23823, 14160, 6), 19, 0x4124309c269c862414d5860b⟩,
  ⟨(23823, 36253, 0), 20, 0x5960881a2330490504866c02a⟩,
  ⟨(23823, 36253, 6), 20, 0x5960881a23334245b4e16c0ed⟩,
  ⟨(23823, 36253, 7), 20, 0x4411058de50c14158490099aa⟩,
  ⟨(23823, 36253, 11), 20, 0x309e781c1121890534c168606⟩,
  ⟨(23870, 13927, 5), 20, 0x309e781c11591012208622a04⟩,
  ⟨(24134, 21560, 1), 20, 0x4853030dc3810d021dab22027⟩,
  ⟨(24139, 6213, 4), 20, 0x309e781c110a14481c30584f0⟩,
  ⟨(24503, 7853, 11), 18, 0x20b8206f284c1685a709208⟩,
  ⟨(24559, 38629, 2), 20, 0x42cac0b9e55b48a6850440608⟩,
  ⟨(24559, 38629, 9), 19, 0x402b681e24356d82c2d48561⟩,
  ⟨(24568, 664, 0), 18, 0x88809e2404c4818266ada4⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group18_checked : depthFiveAPCQIRepairWordsCase0Group18.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group19 : List CosetSolutionWord := [
  ⟨(24568, 664, 1), 19, 0x402b681e0224272412180606⟩,
  ⟨(24568, 664, 5), 18, 0x88809e24b4d00ac266ada4⟩,
  ⟨(24582, 37805, 9), 20, 0x43d038ade35c02721c2d411a7⟩,
  ⟨(24694, 18004, 4), 19, 0x402b681e022c90585b04b510⟩,
  ⟨(24887, 23055, 2), 20, 0x4853030dc36a886692045852d⟩,
  ⟨(25020, 9558, 6), 19, 0x417040de5825a8222060c150⟩,
  ⟨(25020, 39359, 3), 19, 0x417040de3691a60adb009c2a⟩,
  ⟨(25031, 24444, 9), 19, 0x417040de509da46ada721e0b⟩,
  ⟨(25087, 16458, 1), 20, 0x309e781c110a42a6860143550⟩,
  ⟨(25116, 7633, 1), 18, 0x88809e24060469c896a5b0⟩,
  ⟨(25116, 7633, 8), 20, 0x42da9809e24b43021e086a5b0⟩,
  ⟨(25116, 19602, 11), 19, 0x402b681e021d6d21e0158609⟩,
  ⟨(25161, 38511, 5), 20, 0x4404f1b4058188881a086a141⟩,
  ⟨(25161, 38511, 10), 19, 0x220278da02c16d4116d48561⟩,
  ⟨(25195, 18986, 9), 20, 0x4404f2c005304d051121490e1⟩,
  ⟨(25236, 7896, 0), 19, 0x402b681e0810cd38530090d0⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group19_checked : depthFiveAPCQIRepairWordsCase0Group19.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group20 : List CosetSolutionWord := [
  ⟨(25236, 7896, 1), 19, 0x402b681e08110154170090d0⟩,
  ⟨(25236, 7896, 2), 20, 0x4852d589c03b5303350d43489⟩,
  ⟨(25236, 7896, 8), 19, 0x402b681e081161535216c170⟩,
  ⟨(25236, 7896, 11), 19, 0x402b681e081101540c16c170⟩,
  ⟨(25333, 17734, 6), 20, 0x4416482c2d2220b611c370d68⟩,
  ⟨(25345, 5886, 1), 20, 0x4411058de381e014b4d009e04⟩,
  ⟨(25780, 2771, 8), 20, 0x4410d309e22202a0ae01440cd⟩,
  ⟨(25780, 10019, 6), 19, 0x402d581e231101334e430604⟩,
  ⟨(25780, 10019, 7), 19, 0x402d581e23112d5b4e430604⟩,
  ⟨(25780, 14529, 8), 19, 0x184f3c0e0790c43c1013856d⟩,
  ⟨(25780, 22810, 2), 20, 0x3402d501e23b56d3402b09206⟩,
  ⟨(25812, 9442, 8), 18, 0x88809e24b4cd4c0860ac27⟩,
  ⟨(25812, 16353, 2), 19, 0x417040de5804e92360824030⟩,
  ⟨(25949, 32012, 0), 20, 0x42cb1114e25c104306076a027⟩,
  ⟨(25957, 20301, 0), 20, 0x43d038ade381a080b4870b50d⟩,
  ⟨(26155, 23435, 0), 19, 0x4124309c0441415c02624090⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group20_checked : depthFiveAPCQIRepairWordsCase0Group20.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group21 : List CosetSolutionWord := [
  ⟨(26155, 23435, 2), 20, 0x5960881a25691b0434eb69204⟩,
  ⟨(26188, 18555, 5), 19, 0x208b695e50ae0682a090a08d⟩,
  ⟨(26341, 7488, 7), 18, 0x20b8206f29c3021e0821e04⟩,
  ⟨(26380, 35075, 7), 20, 0x4404f2a805335303352d09941⟩,
  ⟨(26429, 18467, 2), 20, 0x309e781c1122da1506016a1ab⟩,
  ⟨(26437, 38529, 1), 20, 0x309e781c0f6912181da96a48d⟩,
  ⟨(26591, 1733, 3), 19, 0x1104595e381a0b69c89821a4⟩,
  ⟨(26789, 1687, 2), 18, 0x1658220688d0a6848809201⟩,
  ⟨(26789, 29152, 5), 20, 0x309e781c0f226070ae044c030⟩,
  ⟨(26819, 32313, 1), 20, 0x309e781c114052d826043354d⟩,
  ⟨(26819, 32313, 5), 20, 0x32c87801e2225a90b550311a9⟩,
  ⟨(26819, 32313, 9), 19, 0x402b681e021a0b821ab8112d⟩,
  ⟨(26956, 16073, 0), 19, 0x417040de350607225ab685b0⟩,
  ⟨(27085, 32210, 4), 20, 0x4405100d434c12d504cd2182a⟩,
  ⟨(27389, 17844, 6), 19, 0x417040de36857032db022c90⟩,
  ⟨(27389, 19295, 3), 20, 0x4404f1b4058188909d2d44170⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group21_checked : depthFiveAPCQIRepairWordsCase0Group21.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group22 : List CosetSolutionWord := [
  ⟨(27389, 19295, 4), 19, 0x220278da02c0c4484c14c170⟩,
  ⟨(27389, 19295, 7), 20, 0x4404f1b4058188653561410d0⟩,
  ⟨(27389, 19295, 11), 20, 0x4404f1b405818890ae0654170⟩,
  ⟨(27635, 19004, 11), 20, 0x42cac0b9e53120a23521411a9⟩,
  ⟨(27639, 13928, 3), 18, 0x88809e2310e12412d81130⟩,
  ⟨(27639, 18991, 4), 20, 0x440c1409e06a8286a02d0988d⟩,
  ⟨(27821, 24035, 5), 20, 0x24121589e2234f0411300912d⟩,
  ⟨(27922, 10651, 1), 20, 0x4808e1182c3052d22c8b829a7⟩,
  ⟨(27922, 10651, 3), 19, 0x2da6812046a90d389e259206⟩,
  ⟨(28041, 404, 0), 19, 0x417040de344101236090aa0b⟩,
  ⟨(28041, 404, 1), 19, 0x417040de5441015c1446a20a⟩,
  ⟨(28041, 8971, 4), 20, 0x415e388a007850d2354d4b48b⟩,
  ⟨(28041, 8971, 7), 20, 0x9888834296a9a61380b234d0⟩,
  ⟨(28041, 8971, 9), 20, 0x3010550cce140245056149130⟩,
  ⟨(28129, 16160, 0), 20, 0x4410d309e038606511a76ae01⟩,
  ⟨(28157, 33546, 2), 19, 0x4121589e0535213920b0aa04⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group22_checked : depthFiveAPCQIRepairWordsCase0Group22.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group23 : List CosetSolutionWord := [
  ⟨(28418, 40285, 8), 19, 0x1104809e2312062208669c8b⟩,
  ⟨(28445, 31713, 1), 19, 0x22086984f011a62209009110⟩,
  ⟨(28445, 31713, 8), 19, 0x22060a04f141216c0296ac87⟩,
  ⟨(28493, 33680, 8), 18, 0x20b8206f1982b698246a209⟩,
  ⟨(28564, 22558, 7), 20, 0x4404f1c00534144441414910d⟩,
  ⟨(28810, 31880, 1), 19, 0x417040de50996122c8a804ed⟩,
  ⟨(28810, 31880, 10), 19, 0x417040de50996122c876914d⟩,
  ⟨(28810, 32663, 1), 19, 0x1104595e33056d4060880489⟩,
  ⟨(28810, 32663, 5), 20, 0x440c1409e2304896a20921e0a⟩,
  ⟨(28810, 32663, 7), 19, 0x22060a04f12db04410d5c141⟩,
  ⟨(28810, 32663, 11), 19, 0x1104595e3304c4434280b608⟩,
  ⟨(28955, 31784, 10), 19, 0x22086984f110ed441444402b⟩,
  ⟨(29000, 863, 0), 18, 0x882404f1260a09a0982c30⟩,
  ⟨(29266, 31878, 1), 17, 0x105c1037942a6c1244242d⟩,
  ⟨(29266, 31878, 7), 17, 0x105c1037942a6c0c4540ed⟩,
  ⟨(29385, 16175, 1), 20, 0x5960881a25306070a48d305a4⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group23_checked : depthFiveAPCQIRepairWordsCase0Group23.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Part2 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase0Group16 ++
  depthFiveAPCQIRepairWordsCase0Group17 ++
  depthFiveAPCQIRepairWordsCase0Group18 ++
  depthFiveAPCQIRepairWordsCase0Group19 ++
  depthFiveAPCQIRepairWordsCase0Group20 ++
  depthFiveAPCQIRepairWordsCase0Group21 ++
  depthFiveAPCQIRepairWordsCase0Group22 ++
  depthFiveAPCQIRepairWordsCase0Group23

theorem depthFiveAPCQIRepairWordsCase0Part2_checked : depthFiveAPCQIRepairWordsCase0Part2.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase0Part2,
    depthFiveAPCQIRepairWordsCase0Group16_checked,
    depthFiveAPCQIRepairWordsCase0Group17_checked,
    depthFiveAPCQIRepairWordsCase0Group18_checked,
    depthFiveAPCQIRepairWordsCase0Group19_checked,
    depthFiveAPCQIRepairWordsCase0Group20_checked,
    depthFiveAPCQIRepairWordsCase0Group21_checked,
    depthFiveAPCQIRepairWordsCase0Group22_checked,
    depthFiveAPCQIRepairWordsCase0Group23_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
