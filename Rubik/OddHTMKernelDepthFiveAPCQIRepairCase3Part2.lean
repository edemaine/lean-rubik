module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase3Group16 : List CosetSolutionWord := [
  ⟨(19641, 26334, 11), 20, 0xacac239e5434302248b8188a⟩,
  ⟨(19641, 38638, 6), 20, 0x9888809e240570405a46a089⟩,
  ⟨(19759, 5897, 4), 18, 0xed08de3511a7891e78914c⟩,
  ⟨(19928, 26129, 4), 20, 0x2c06d3284e29c50140a76c00d⟩,
  ⟨(20023, 29692, 0), 20, 0x3b46f1c14f39201305618188a⟩,
  ⟨(20100, 9649, 1), 20, 0x38de53b48f3048d09d2121826⟩,
  ⟨(20219, 19001, 8), 20, 0x3b46f1c14f6a4286a4270a60a⟩,
  ⟨(20270, 6004, 1), 20, 0xc0c1409e23b6016a60b0a88d⟩,
  ⟨(20270, 24243, 2), 20, 0x3b46f1c151091a6099414408d⟩,
  ⟨(20587, 28814, 9), 20, 0x3b46f1c14f4848b0912169c89⟩,
  ⟨(20587, 38991, 9), 20, 0x3b46f1b4f16a427229a482db0⟩,
  ⟨(20604, 1364, 8), 20, 0x3b46f1c151698905356d311a4⟩,
  ⟨(20663, 27866, 3), 19, 0x6060a04f11e0724110405a9⟩,
  ⟨(20663, 27866, 6), 20, 0xc0c1409e06a02d50550485a9⟩,
  ⟨(20663, 27866, 7), 19, 0x6060a04f0356d090c16a88b⟩,
  ⟨(21294, 17993, 11), 20, 0xacaf03405334eb82e0433601⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group16_checked : depthFiveAPCQIRepairWordsCase3Group16.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group17 : List CosetSolutionWord := [
  ⟨(21396, 5378, 5), 19, 0x1c6f29da47a6078110d80604⟩,
  ⟨(21984, 21494, 6), 18, 0x2b2bc0710da8219a80adab⟩,
  ⟨(22087, 36377, 5), 20, 0x38de53b4913c14d225a13856d⟩,
  ⟨(22087, 36377, 11), 20, 0x3b46f1c14f340276c086825ab⟩,
  ⟨(22087, 36495, 0), 20, 0xacaf11c43819a60a9a882087⟩,
  ⟨(22087, 36495, 1), 20, 0xacaf11c43819a881c2b0a42a⟩,
  ⟨(22137, 21078, 3), 20, 0x3b46f1c1510b52d510c433608⟩,
  ⟨(22137, 21078, 11), 20, 0x3b46f1c1510b4d05112433608⟩,
  ⟨(22280, 4034, 3), 20, 0x3b46f1b4ef5c16d098300c14d⟩,
  ⟨(22280, 27256, 0), 20, 0x2342a228f1204f0481c8041ab⟩,
  ⟨(23124, 8235, 10), 20, 0x3b46f1b4ef311644854169da7⟩,
  ⟨(23124, 8483, 10), 20, 0xc10d309e221886241445c161⟩,
  ⟨(23124, 13418, 10), 20, 0x38de53c0314110134124685a6⟩,
  ⟨(23124, 13835, 3), 18, 0x292a8b10a8476820781142⟩,
  ⟨(23124, 22167, 6), 19, 0x52119cae808f01287003545⟩,
  ⟨(23471, 4561, 5), 20, 0x3b46f1b4ef5c164405aa22889⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group17_checked : depthFiveAPCQIRepairWordsCase3Group17.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group18 : List CosetSolutionWord := [
  ⟨(23628, 383, 6), 20, 0xacb100d42584f0484e1825a8⟩,
  ⟨(23664, 8437, 8), 19, 0x1da378da77ada62242a0b4ed⟩,
  ⟨(23758, 18349, 6), 20, 0x38de53b48f335015b48969890⟩,
  ⟨(23819, 11673, 3), 20, 0x3b46f1b4ef3a5a48110a82c30⟩,
  ⟨(23823, 14160, 6), 20, 0x3b46f1c14f484c121a066a5b0⟩,
  ⟨(23823, 36253, 0), 20, 0x3b46f1b4f1540244060882090⟩,
  ⟨(23823, 36253, 6), 19, 0x1da378da77a1a4541100b429⟩,
  ⟨(23823, 36253, 7), 20, 0x3b46f1b4f13b4244c08822490⟩,
  ⟨(23823, 36253, 11), 20, 0x3b46f1b4ef434876a4900c0ca⟩,
  ⟨(23870, 13927, 5), 20, 0xacaf029a219a0151161591ab⟩,
  ⟨(24134, 21560, 1), 20, 0x3b46f1b4ef340e45b430434cd⟩,
  ⟨(24139, 6213, 4), 20, 0x3b46f1c14f686098282709a04⟩,
  ⟨(24503, 7853, 11), 20, 0x3b46f1c14f4920b6854d31104⟩,
  ⟨(24559, 38629, 2), 20, 0xacac0b9e55b48a6850440608⟩,
  ⟨(24559, 38629, 9), 20, 0xacac0b9e53120a235214c089⟩,
  ⟨(24568, 664, 0), 19, 0x1c8d304c169da623c6888cc5⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group18_checked : depthFiveAPCQIRepairWordsCase3Group18.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group19 : List CosetSolutionWord := [
  ⟨(24568, 664, 1), 20, 0xada9809e2404c4818266ada4⟩,
  ⟨(24568, 664, 5), 20, 0x9888809e24b4d00ac266ada4⟩,
  ⟨(24582, 37805, 9), 20, 0x3b46f1c14f3356d38541805a8⟩,
  ⟨(24694, 18004, 4), 20, 0x3b46f1c14f3054482c2d81a07⟩,
  ⟨(24887, 23055, 2), 20, 0x6808f3b543099a66c0c46ac88⟩,
  ⟨(25020, 9558, 6), 19, 0x1c6f29da47a1a8486080c090⟩,
  ⟨(25020, 39359, 3), 20, 0x6a024489e021e0b0ada13856d⟩,
  ⟨(25031, 24444, 9), 19, 0x5700a08781da81b86181168⟩,
  ⟨(25087, 16458, 1), 20, 0x6808f534e54c09009e0922c2a⟩,
  ⟨(25116, 7633, 1), 20, 0x38de53c02f4409009e0621e0a⟩,
  ⟨(25116, 7633, 8), 19, 0x1c6f29e017a4300b4e14b4e1⟩,
  ⟨(25116, 19602, 11), 20, 0x3b50b1b8a961208219ab09150⟩,
  ⟨(25161, 38511, 5), 20, 0xc04f1b4058188881a086a141⟩,
  ⟨(25161, 38511, 10), 19, 0x60278da02c16d4116d48561⟩,
  ⟨(25195, 18986, 9), 20, 0xc04f2c005304d051121490e1⟩,
  ⟨(25236, 7896, 0), 19, 0x1c6f29da48b4902202a69827⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group19_checked : depthFiveAPCQIRepairWordsCase3Group19.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group20 : List CosetSolutionWord := [
  ⟨(25236, 7896, 1), 20, 0x38de53b491692044b4e13a427⟩,
  ⟨(25236, 7896, 2), 20, 0x38de53b49169204590cb22027⟩,
  ⟨(25236, 7896, 8), 20, 0x38de53b49169204340e14c109⟩,
  ⟨(25236, 7896, 11), 19, 0x1c6f29da48b490220278188a⟩,
  ⟨(25333, 17734, 6), 19, 0x1a043b4c4690ed415c5441aa⟩,
  ⟨(25345, 5886, 1), 20, 0xc11058de381e014b4d009e04⟩,
  ⟨(25780, 2771, 8), 20, 0xc10d309e22202a0ae01440cd⟩,
  ⟨(25780, 10019, 6), 20, 0x3b46f1b4ef0a0888182a684ed⟩,
  ⟨(25780, 10019, 7), 20, 0x3b46f1b4ef0a6096988a8114d⟩,
  ⟨(25780, 14529, 8), 20, 0x3b46f1b4f13342d504e921890⟩,
  ⟨(25780, 22810, 2), 20, 0x3b46f1c14f0ada78188b0b48a⟩,
  ⟨(25812, 9442, 8), 20, 0x9888809e24b4cd4c0860ac27⟩,
  ⟨(25812, 16353, 2), 19, 0x1c6f29da479e0169a0709830⟩,
  ⟨(25949, 32012, 0), 19, 0x34e4099a8218814b04f03026⟩,
  ⟨(25957, 20301, 0), 20, 0xbd038ade381a080b4870b50d⟩,
  ⟨(26155, 23435, 0), 20, 0x3b46f1b4f109829821ab6ae07⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group20_checked : depthFiveAPCQIRepairWordsCase3Group20.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group21 : List CosetSolutionWord := [
  ⟨(26155, 23435, 2), 20, 0x3b46f1b4f10ae086a42b09a07⟩,
  ⟨(26188, 18555, 5), 19, 0x48b695e50ae0682a090a08d⟩,
  ⟨(26341, 7488, 7), 20, 0x38de53c0316a02d3c101805ab⟩,
  ⟨(26380, 35075, 7), 20, 0x3b46f1b4f169941240266a08b⟩,
  ⟨(26429, 18467, 2), 20, 0x8286e11d821c08d391100ae0b⟩,
  ⟨(26437, 38529, 1), 20, 0x6a024489e06a1a9805a44b4eb⟩,
  ⟨(26591, 1733, 3), 20, 0x38de53c0316848b698300a20b⟩,
  ⟨(26789, 1687, 2), 20, 0x69c4e2a9c21c16d22c904c027⟩,
  ⟨(26789, 29152, 5), 19, 0x1a3389a309da23c449311a4⟩,
  ⟨(26819, 32313, 1), 20, 0xb8ec595e5336014c16449144⟩,
  ⟨(26819, 32313, 5), 20, 0x4b4cd218305b52d12c8e59e03⟩,
  ⟨(26819, 32313, 9), 20, 0xb8ec595e533601410c449144⟩,
  ⟨(26956, 16073, 0), 20, 0x3b46f1c1510c1703b4300ae04⟩,
  ⟨(27085, 32210, 4), 20, 0xc05100d434c12d504cd2182a⟩,
  ⟨(27389, 17844, 6), 20, 0x3b46f1b4ef3c0c43b56443521⟩,
  ⟨(27389, 19295, 3), 20, 0xc04f1b4058188909d2d44170⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group21_checked : depthFiveAPCQIRepairWordsCase3Group21.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group22 : List CosetSolutionWord := [
  ⟨(27389, 19295, 4), 19, 0x60278da02c0c4484c14c170⟩,
  ⟨(27389, 19295, 7), 20, 0xc04f1b4058188653561410d0⟩,
  ⟨(27389, 19295, 11), 20, 0xc04f1b405818890ae0654170⟩,
  ⟨(27635, 19004, 11), 20, 0xacac0b9e53120a23521411a9⟩,
  ⟨(27639, 13928, 3), 20, 0x9888809e2310e12412d81130⟩,
  ⟨(27639, 18991, 4), 20, 0xc0c1409e06a8286a02d0988d⟩,
  ⟨(27821, 24035, 5), 20, 0x2354771181511e7595e82c1a6⟩,
  ⟨(27922, 10651, 1), 20, 0x3b46f1c14f3a4898282d23488⟩,
  ⟨(27922, 10651, 3), 20, 0x3b46f1c14f334ca8282d23488⟩,
  ⟨(28041, 404, 0), 20, 0xacaf11c43819a88288b221a7⟩,
  ⟨(28041, 404, 1), 20, 0xacaf11c43819a881c266a5a7⟩,
  ⟨(28041, 8971, 4), 20, 0x3b46f1c14f4b42a2242d82206⟩,
  ⟨(28041, 8971, 7), 20, 0x38de53b4913c14d225a1510c1⟩,
  ⟨(28041, 8971, 9), 20, 0x3b46f1c14f340276c08b22206⟩,
  ⟨(28129, 16160, 0), 20, 0xc10d309e038606511a76ae01⟩,
  ⟨(28157, 33546, 2), 20, 0x3b46f1c14f4914d219a43b42d⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group22_checked : depthFiveAPCQIRepairWordsCase3Group22.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group23 : List CosetSolutionWord := [
  ⟨(28418, 40285, 8), 20, 0xc04f2a845334cd4056d22207⟩,
  ⟨(28445, 31713, 1), 19, 0x3081384ef09dc160a0078510⟩,
  ⟨(28445, 31713, 8), 19, 0x10e181dca229a160d4578510⟩,
  ⟨(28493, 33680, 8), 19, 0x60278e02198266aa04584c4⟩,
  ⟨(28564, 22558, 7), 19, 0x1da378da789a0a6c08d40561⟩,
  ⟨(28810, 31880, 1), 19, 0x6086984f11da7225a709890⟩,
  ⟨(28810, 31880, 10), 20, 0x38de53b48f490e16a02d8182a⟩,
  ⟨(28810, 32663, 1), 19, 0x1da378e0a7a1ab2416d58570⟩,
  ⟨(28810, 32663, 5), 19, 0x1da378e0a7a4860b4c130570⟩,
  ⟨(28810, 32663, 7), 19, 0x1da378e0a7a1a6804d0340d0⟩,
  ⟨(28810, 32663, 11), 20, 0x3b46f1c14f32a06690cd58570⟩,
  ⟨(28955, 31784, 10), 20, 0x38de53b48f490e16a5a1219a9⟩,
  ⟨(29000, 863, 0), 20, 0x6808f534e5410c16a88b82e01⟩,
  ⟨(29266, 31878, 1), 19, 0x6086984f111505b48709890⟩,
  ⟨(29266, 31878, 7), 20, 0x3b46f1b4ef5c0262356d5920b⟩,
  ⟨(29385, 16175, 1), 20, 0x6808f534e309a066a1a122e08⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group23_checked : depthFiveAPCQIRepairWordsCase3Group23.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Part2 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase3Group16 ++
  depthFiveAPCQIRepairWordsCase3Group17 ++
  depthFiveAPCQIRepairWordsCase3Group18 ++
  depthFiveAPCQIRepairWordsCase3Group19 ++
  depthFiveAPCQIRepairWordsCase3Group20 ++
  depthFiveAPCQIRepairWordsCase3Group21 ++
  depthFiveAPCQIRepairWordsCase3Group22 ++
  depthFiveAPCQIRepairWordsCase3Group23

theorem depthFiveAPCQIRepairWordsCase3Part2_checked : depthFiveAPCQIRepairWordsCase3Part2.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase3Part2,
    depthFiveAPCQIRepairWordsCase3Group16_checked,
    depthFiveAPCQIRepairWordsCase3Group17_checked,
    depthFiveAPCQIRepairWordsCase3Group18_checked,
    depthFiveAPCQIRepairWordsCase3Group19_checked,
    depthFiveAPCQIRepairWordsCase3Group20_checked,
    depthFiveAPCQIRepairWordsCase3Group21_checked,
    depthFiveAPCQIRepairWordsCase3Group22_checked,
    depthFiveAPCQIRepairWordsCase3Group23_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
