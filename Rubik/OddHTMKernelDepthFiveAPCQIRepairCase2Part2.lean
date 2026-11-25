module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase2Group16 : List CosetSolutionWord := [
  ⟨(19641, 26334, 11), 20, 0x32cac239e5434302248b8188a⟩,
  ⟨(19641, 38638, 6), 19, 0x1c88809e240570405a46a089⟩,
  ⟨(19759, 5897, 4), 18, 0x905850d22c8180d477a8e3⟩,
  ⟨(19928, 26129, 4), 20, 0x3c02b681e0220290c1015b4c1⟩,
  ⟨(20023, 29692, 0), 20, 0x3c17040de5434270b524405a4⟩,
  ⟨(20100, 9649, 1), 19, 0x4c45c1ab334882312270910⟩,
  ⟨(20219, 19001, 8), 20, 0x3116d2bc25685a96a08709a0b⟩,
  ⟨(20270, 6004, 1), 20, 0x340c1409e23b6016a60b0a88d⟩,
  ⟨(20270, 24243, 2), 20, 0x3404f1b403440cd505043120a⟩,
  ⟨(20587, 28814, 9), 20, 0x32da9809e230601225ab82608⟩,
  ⟨(20587, 38991, 9), 20, 0x590d0489e048601818270c10d⟩,
  ⟨(20604, 1364, 8), 20, 0x440e03c48619ab0c0886c02a⟩,
  ⟨(20663, 27866, 3), 19, 0x1a060a04f11e0724110405a9⟩,
  ⟨(20663, 27866, 6), 20, 0x340c1409e06a02d50550485a9⟩,
  ⟨(20663, 27866, 7), 19, 0x1a060a04f0356d090c16a88b⟩,
  ⟨(21294, 17993, 11), 20, 0x32caf03405334eb82e0433601⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group16_checked : depthFiveAPCQIRepairWordsCase2Group16.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group17 : List CosetSolutionWord := [
  ⟨(21396, 5378, 5), 20, 0x3c02d581e05b4d00ada86a829⟩,
  ⟨(21984, 21494, 6), 18, 0xcb2bc0710da8219a80adab⟩,
  ⟨(22087, 36377, 5), 20, 0x33d038ade50b60a6982448501⟩,
  ⟨(22087, 36377, 11), 20, 0x21c86809e022da82352d585ab⟩,
  ⟨(22087, 36495, 0), 19, 0x11046ada14916d53c0e14487⟩,
  ⟨(22087, 36495, 1), 19, 0x350d390e44c0c44440e14487⟩,
  ⟨(22137, 21078, 3), 20, 0x3116d2bc25404cd8110d4114d⟩,
  ⟨(22137, 21078, 11), 20, 0x33d038ade5440c45c12169209⟩,
  ⟨(22280, 4034, 3), 19, 0x2da6695e33b4d021c8809206⟩,
  ⟨(22280, 27256, 0), 20, 0x409e781c114b4f0099a480504⟩,
  ⟨(23124, 8235, 10), 19, 0x204f3c0e0791105056d54161⟩,
  ⟨(23124, 8483, 10), 20, 0x3410d309e221886241445c161⟩,
  ⟨(23124, 13418, 10), 20, 0x32caf0404330564434286a087⟩,
  ⟨(23124, 13835, 3), 18, 0xc92a8b10a8476820781142⟩,
  ⟨(23124, 22167, 6), 19, 0x34c91a8b12286a684a768db0⟩,
  ⟨(23471, 4561, 5), 20, 0x3411058de55c0244352169c27⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group17_checked : depthFiveAPCQIRepairWordsCase2Group17.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group18 : List CosetSolutionWord := [
  ⟨(23628, 383, 6), 20, 0x32cb100d42584f0484e1825a8⟩,
  ⟨(23664, 8437, 8), 20, 0x33d038ade33c10d4851040541⟩,
  ⟨(23758, 18349, 6), 20, 0x338ec22caf199446a12182e06⟩,
  ⟨(23819, 11673, 3), 20, 0x21c86809e0218290ae0140550⟩,
  ⟨(23823, 14160, 6), 19, 0x1a086984f0213022204440f0⟩,
  ⟨(23823, 36253, 0), 20, 0x312086984f141016860722da1⟩,
  ⟨(23823, 36253, 6), 20, 0x434ea7a4af1850d584876a5ab⟩,
  ⟨(23823, 36253, 7), 20, 0x3411058de50c14158490099aa⟩,
  ⟨(23823, 36253, 11), 20, 0x409e781c1121890534c168606⟩,
  ⟨(23870, 13927, 5), 20, 0x409e781c11591012208622a04⟩,
  ⟨(24134, 21560, 1), 20, 0x82e043910d4856d138b10bca2⟩,
  ⟨(24139, 6213, 4), 20, 0x3356e2bc6e091a66a1ab6ac27⟩,
  ⟨(24503, 7853, 11), 19, 0x1e0b8206f284c1685a709208⟩,
  ⟨(24559, 38629, 2), 20, 0x32cac0b9e55b48a6850440608⟩,
  ⟨(24559, 38629, 9), 20, 0x32cac0b9e53120a235214c089⟩,
  ⟨(24568, 664, 0), 19, 0x1c88809e2404c4818266ada4⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group18_checked : depthFiveAPCQIRepairWordsCase2Group18.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group19 : List CosetSolutionWord := [
  ⟨(24568, 664, 1), 20, 0x32da9809e2404c4818266ada4⟩,
  ⟨(24568, 664, 5), 19, 0x1c88809e24b4d00ac266ada4⟩,
  ⟨(24582, 37805, 9), 20, 0x33d038ade35c02721c2d411a7⟩,
  ⟨(24694, 18004, 4), 20, 0x340c1409e2540c122c304c121⟩,
  ⟨(24887, 23055, 2), 20, 0x5b8c37a1c50b4d0225a451121⟩,
  ⟨(25020, 9558, 6), 20, 0x3c17040de5825a8222060c150⟩,
  ⟨(25020, 39359, 3), 20, 0x3c17040de3691a60adb009c2a⟩,
  ⟨(25031, 24444, 9), 20, 0x3c17040de509da46ada721e0b⟩,
  ⟨(25087, 16458, 1), 20, 0x409e781c110a42a6860143550⟩,
  ⟨(25116, 7633, 1), 19, 0x1c88809e24060469c896a5b0⟩,
  ⟨(25116, 7633, 8), 20, 0x32da9809e24b43021e086a5b0⟩,
  ⟨(25116, 19602, 11), 20, 0x3c02b681e021d6d21e0158609⟩,
  ⟨(25161, 38511, 5), 20, 0x3404f1b4058188881a086a141⟩,
  ⟨(25161, 38511, 10), 19, 0x1a0278da02c16d4116d48561⟩,
  ⟨(25195, 18986, 9), 20, 0x3404f2c005304d051121490e1⟩,
  ⟨(25236, 7896, 0), 20, 0x3c02b681e0810cd38530090d0⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group19_checked : depthFiveAPCQIRepairWordsCase2Group19.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group20 : List CosetSolutionWord := [
  ⟨(25236, 7896, 1), 20, 0x340c1409e06a82b21a01225a1⟩,
  ⟨(25236, 7896, 2), 20, 0x590d0489e06a82b21a01225a1⟩,
  ⟨(25236, 7896, 8), 20, 0x3411058de5535043052d43489⟩,
  ⟨(25236, 7896, 11), 20, 0x340c1409e06a8268182d821a1⟩,
  ⟨(25333, 17734, 6), 20, 0x691446a48b0c1a6711c370d68⟩,
  ⟨(25345, 5886, 1), 20, 0x3411058de381e014b4d009e04⟩,
  ⟨(25780, 2771, 8), 20, 0x3410d309e22202a0ae01440cd⟩,
  ⟨(25780, 10019, 6), 20, 0x3c02d581e231101334e430604⟩,
  ⟨(25780, 10019, 7), 20, 0x3c02d581e23112d5b4e430604⟩,
  ⟨(25780, 14529, 8), 19, 0x204f3c0e0790c43c1013856d⟩,
  ⟨(25780, 22810, 2), 20, 0x3116d2bc23691103917043541⟩,
  ⟨(25812, 9442, 8), 19, 0x1c88809e24b4cd4c0860ac27⟩,
  ⟨(25812, 16353, 2), 20, 0x340c1409e26a5a45b60a6912d⟩,
  ⟨(25949, 32012, 0), 20, 0x32cb1114e25c104306076a027⟩,
  ⟨(25957, 20301, 0), 20, 0x33d038ade381a080b4870b50d⟩,
  ⟨(26155, 23435, 0), 20, 0x3c124309c0441415c02624090⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group20_checked : depthFiveAPCQIRepairWordsCase2Group20.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group21 : List CosetSolutionWord := [
  ⟨(26155, 23435, 2), 20, 0x699a869e080c087785ab389c0⟩,
  ⟨(26188, 18555, 5), 19, 0x188b695e50ae0682a090a08d⟩,
  ⟨(26341, 7488, 7), 20, 0x34051114e55352d3054d41170⟩,
  ⟨(26380, 35075, 7), 20, 0x3404f2a805335303352d09941⟩,
  ⟨(26429, 18467, 2), 20, 0x409e781c1122da1506016a1ab⟩,
  ⟨(26437, 38529, 1), 20, 0x409e781c0f6912181da96a48d⟩,
  ⟨(26591, 1733, 3), 20, 0x340c1409e2310c43350d51161⟩,
  ⟨(26789, 1687, 2), 19, 0x1d658220688d0a6848809201⟩,
  ⟨(26789, 29152, 5), 20, 0x3410d309e03b48a804ed5c104⟩,
  ⟨(26819, 32313, 1), 20, 0x338ec595e5336014c16449144⟩,
  ⟨(26819, 32313, 5), 20, 0x42c87801e2225a90b550311a9⟩,
  ⟨(26819, 32313, 9), 20, 0x338ec595e533601410c449144⟩,
  ⟨(26956, 16073, 0), 20, 0x3c17040de350607225ab685b0⟩,
  ⟨(27085, 32210, 4), 20, 0x3405100d434c12d504cd2182a⟩,
  ⟨(27389, 17844, 6), 19, 0x40e44912450504315c54b030⟩,
  ⟨(27389, 19295, 3), 20, 0x3404f1b4058188909d2d44170⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group21_checked : depthFiveAPCQIRepairWordsCase2Group21.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group22 : List CosetSolutionWord := [
  ⟨(27389, 19295, 4), 19, 0x1a0278da02c0c4484c14c170⟩,
  ⟨(27389, 19295, 7), 20, 0x3404f1b4058188653561410d0⟩,
  ⟨(27389, 19295, 11), 20, 0x3404f1b405818890ae0654170⟩,
  ⟨(27635, 19004, 11), 20, 0x32cac0b9e53120a23521411a9⟩,
  ⟨(27639, 13928, 3), 19, 0x1c88809e2310e12412d81130⟩,
  ⟨(27639, 18991, 4), 20, 0x340c1409e06a8286a02d0988d⟩,
  ⟨(27821, 24035, 5), 20, 0x6a02723521821a6898a61a88e⟩,
  ⟨(27922, 10651, 1), 20, 0x534c448de36ae092402622c2b⟩,
  ⟨(27922, 10651, 3), 19, 0x2606811a46a910509e259206⟩,
  ⟨(28041, 404, 0), 20, 0x32caf11c43819a88288b221a7⟩,
  ⟨(28041, 404, 1), 20, 0x32caf11c43819a881c266a5a7⟩,
  ⟨(28041, 8971, 4), 20, 0x21c86809e022da98112431206⟩,
  ⟨(28041, 8971, 7), 20, 0x4916d4c0c4505ab1b0b00bd71⟩,
  ⟨(28041, 8971, 9), 20, 0x21c86809e0218890c13059206⟩,
  ⟨(28129, 16160, 0), 20, 0x3410d309e038606511a76ae01⟩,
  ⟨(28157, 33546, 2), 20, 0x33d038ade53860a821a14912d⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group22_checked : depthFiveAPCQIRepairWordsCase2Group22.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group23 : List CosetSolutionWord := [
  ⟨(28418, 40285, 8), 20, 0x3404f2a845334cd4056d22207⟩,
  ⟨(28445, 31713, 1), 19, 0x1a086984f011a62209009110⟩,
  ⟨(28445, 31713, 8), 19, 0x34290a0860a1aa68d47728e3⟩,
  ⟨(28493, 33680, 8), 19, 0x1a0278e02198266aa04584c4⟩,
  ⟨(28564, 22558, 7), 20, 0x3404f1c00534144441414910d⟩,
  ⟨(28810, 31880, 1), 19, 0x1a086984f11da7225a709890⟩,
  ⟨(28810, 31880, 10), 19, 0x1a086984f11da721a070a490⟩,
  ⟨(28810, 32663, 1), 19, 0x1a060a04f118244b52134141⟩,
  ⟨(28810, 32663, 5), 20, 0x340c1409e2304896a20921e0a⟩,
  ⟨(28810, 32663, 7), 19, 0x1a060a04f12db04410d5c141⟩,
  ⟨(28810, 32663, 11), 20, 0x340c1409e2304865112d5c141⟩,
  ⟨(28955, 31784, 10), 19, 0x1a086984f110ed441444402b⟩,
  ⟨(29000, 863, 0), 19, 0x1c882404f1260a09a0982c30⟩,
  ⟨(29266, 31878, 1), 19, 0x1a086984f111505b48709890⟩,
  ⟨(29266, 31878, 7), 19, 0x1a086984f134f00a0303c0c4⟩,
  ⟨(29385, 16175, 1), 20, 0x5b8c37a1c30a0904412458510⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group23_checked : depthFiveAPCQIRepairWordsCase2Group23.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Part2 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase2Group16 ++
  depthFiveAPCQIRepairWordsCase2Group17 ++
  depthFiveAPCQIRepairWordsCase2Group18 ++
  depthFiveAPCQIRepairWordsCase2Group19 ++
  depthFiveAPCQIRepairWordsCase2Group20 ++
  depthFiveAPCQIRepairWordsCase2Group21 ++
  depthFiveAPCQIRepairWordsCase2Group22 ++
  depthFiveAPCQIRepairWordsCase2Group23

theorem depthFiveAPCQIRepairWordsCase2Part2_checked : depthFiveAPCQIRepairWordsCase2Part2.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase2Part2,
    depthFiveAPCQIRepairWordsCase2Group16_checked,
    depthFiveAPCQIRepairWordsCase2Group17_checked,
    depthFiveAPCQIRepairWordsCase2Group18_checked,
    depthFiveAPCQIRepairWordsCase2Group19_checked,
    depthFiveAPCQIRepairWordsCase2Group20_checked,
    depthFiveAPCQIRepairWordsCase2Group21_checked,
    depthFiveAPCQIRepairWordsCase2Group22_checked,
    depthFiveAPCQIRepairWordsCase2Group23_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
