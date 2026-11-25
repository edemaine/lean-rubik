module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase1Group16 : List CosetSolutionWord := [
  ⟨(19641, 26334, 11), 20, 0x3240e1182c3c08d340cd4920a⟩,
  ⟨(19641, 38638, 6), 19, 0x30ec595e53402721a074920b⟩,
  ⟨(19759, 5897, 4), 18, 0x2e2400f1314c0b8277408e⟩,
  ⟨(19928, 26129, 4), 19, 0x30ec5b4af299a66a830340d0⟩,
  ⟨(20023, 29692, 0), 20, 0x3b54f495e34b48d09a076a1ab⟩,
  ⟨(20100, 9649, 1), 20, 0x4914c2bc6e090d03b4d031121⟩,
  ⟨(20219, 19001, 8), 20, 0x61d84595e33242d4c10438490⟩,
  ⟨(20270, 6004, 1), 20, 0x6c0c1409e23b6016a60b0a88d⟩,
  ⟨(20270, 24243, 2), 20, 0x6c04f1b403440cd505043120a⟩,
  ⟨(20587, 28814, 9), 20, 0x6ada9809e230601225ab82608⟩,
  ⟨(20587, 38991, 9), 20, 0x4240e1202c0914d4402b68564⟩,
  ⟨(20604, 1364, 8), 20, 0x3240e1182e091016a1a8229ab⟩,
  ⟨(20663, 27866, 3), 19, 0x36060a04f11e0724110405a9⟩,
  ⟨(20663, 27866, 6), 20, 0x61d84809e2310c482c8d33426⟩,
  ⟨(20663, 27866, 7), 20, 0x61d84809e2310c481a045b426⟩,
  ⟨(21294, 17993, 11), 20, 0x6acaf03405334eb82e0433601⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group16_checked : depthFiveAPCQIRepairWordsCase1Group16.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group17 : List CosetSolutionWord := [
  ⟨(21396, 5378, 5), 20, 0x39130011c2305a9825ab6a429⟩,
  ⟨(21984, 21494, 6), 19, 0x212070901622070982b23609⟩,
  ⟨(22087, 36377, 5), 20, 0x3b54f495e3411243056d099b0⟩,
  ⟨(22087, 36377, 11), 20, 0x6440e881e24b42b22a096a427⟩,
  ⟨(22087, 36495, 0), 20, 0x3b54f495e3099415412482c2d⟩,
  ⟨(22087, 36495, 1), 19, 0x26060b4296a0813440e14487⟩,
  ⟨(22137, 21078, 3), 20, 0x6916d2bc25404cd8110d4114d⟩,
  ⟨(22137, 21078, 11), 20, 0x61d84595e34060a6c0896a426⟩,
  ⟨(22280, 4034, 3), 20, 0x6bd038ade55c0e981204440c1⟩,
  ⟨(22280, 27256, 0), 20, 0x3b54f495e34412d3054182da1⟩,
  ⟨(23124, 8235, 10), 19, 0x30ec5b4af29c24434e44056d⟩,
  ⟨(23124, 8483, 10), 19, 0x1123534b1680e13b4478046a⟩,
  ⟨(23124, 13418, 10), 20, 0x61d84809e24c0900a42d30561⟩,
  ⟨(23124, 13835, 3), 18, 0x1a92a8b10a8476820781142⟩,
  ⟨(23124, 22167, 6), 19, 0x352119cae808f01287003545⟩,
  ⟨(23471, 4561, 5), 20, 0x3b54f495e55409043521384c1⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group17_checked : depthFiveAPCQIRepairWordsCase1Group17.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group18 : List CosetSolutionWord := [
  ⟨(23628, 383, 6), 20, 0x39130011c0218900b4c4329a6⟩,
  ⟨(23664, 8437, 8), 20, 0x61d8b695e55048609e0622e0a⟩,
  ⟨(23758, 18349, 6), 20, 0x61d8b695e30c104490f03354d⟩,
  ⟨(23819, 11673, 3), 20, 0x5b0ed2bc6e09c2782e0b0c124⟩,
  ⟨(23823, 14160, 6), 19, 0x36086984f0213022204440f0⟩,
  ⟨(23823, 36253, 0), 20, 0x3b54f495e56982881150590e9⟩,
  ⟨(23823, 36253, 6), 19, 0x1daa7a4af2b570411a70ae06⟩,
  ⟨(23823, 36253, 7), 20, 0x3b54f495e56ae075b42a6ac2b⟩,
  ⟨(23823, 36253, 11), 19, 0x1daa7a4af2b4c1440876ac2b⟩,
  ⟨(23870, 13927, 5), 20, 0x3240e1182c3060b6a1a1804cb⟩,
  ⟨(24134, 21560, 1), 19, 0x1daa7a4af1b52d0ac898114d⟩,
  ⟨(24139, 6213, 4), 18, 0x16e2bc6e091a66a1ab6ac27⟩,
  ⟨(24503, 7853, 11), 20, 0x785aa0a0268120d3950c315c8⟩,
  ⟨(24559, 38629, 2), 20, 0x6acac0b9e55b48a6850440608⟩,
  ⟨(24559, 38629, 9), 20, 0x6acac0b9e53120a235214c089⟩,
  ⟨(24568, 664, 0), 20, 0x69888809e2404c4818266ada4⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group18_checked : depthFiveAPCQIRepairWordsCase1Group18.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group19 : List CosetSolutionWord := [
  ⟨(24568, 664, 1), 20, 0x6ada9809e2404c4818266ada4⟩,
  ⟨(24568, 664, 5), 20, 0x69888809e24b4d00ac266ada4⟩,
  ⟨(24582, 37805, 9), 20, 0x61d8b695e533424485a86a609⟩,
  ⟨(24694, 18004, 4), 19, 0x1165784a851142800e280207⟩,
  ⟨(24887, 23055, 2), 20, 0x3b54f495e30b6096a6014b4e1⟩,
  ⟨(25020, 9558, 6), 20, 0x6c00f4b80671d305b52181da1⟩,
  ⟨(25020, 39359, 3), 20, 0x3c03038de544090220860a029⟩,
  ⟨(25031, 24444, 9), 20, 0x4914c2bc6e24086699a921d24⟩,
  ⟨(25087, 16458, 1), 20, 0x3b54f495e3334886ac896c124⟩,
  ⟨(25116, 7633, 1), 20, 0x69888809e24060469c896a5b0⟩,
  ⟨(25116, 7633, 8), 20, 0x6ada9809e24b43021e086a5b0⟩,
  ⟨(25116, 19602, 11), 20, 0x5b0ed2bc6c821a6091a80a607⟩,
  ⟨(25161, 38511, 5), 20, 0x61d84809e25b57032c3030604⟩,
  ⟨(25161, 38511, 10), 19, 0x30ec2404f1188b0a83030604⟩,
  ⟨(25195, 18986, 9), 20, 0x6c04f2c005304d051121490e1⟩,
  ⟨(25236, 7896, 0), 20, 0x4240e1202c406066a88821829⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group19_checked : depthFiveAPCQIRepairWordsCase1Group19.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group20 : List CosetSolutionWord := [
  ⟨(25236, 7896, 1), 20, 0x4240e1202c4060b09e08819a8⟩,
  ⟨(25236, 7896, 2), 20, 0x4240e1202c4060669c280ada8⟩,
  ⟨(25236, 7896, 8), 20, 0x4240e1202c406066a889819a8⟩,
  ⟨(25236, 7896, 11), 20, 0x4240e1202c406096a826819a8⟩,
  ⟨(25333, 17734, 6), 19, 0x220b6a504691a9695c5441aa⟩,
  ⟨(25345, 5886, 1), 20, 0x4240e1202c4c0880a48969e01⟩,
  ⟨(25780, 2771, 8), 20, 0x61d8b695e55b5413060769101⟩,
  ⟨(25780, 10019, 6), 20, 0x61d84595e3441100b429829a1⟩,
  ⟨(25780, 10019, 7), 20, 0x3240e1182e09c86220286852d⟩,
  ⟨(25780, 14529, 8), 19, 0x30ec5b4af29c24434e4404c4⟩,
  ⟨(25780, 22810, 2), 20, 0x6916d2bc23691103917043541⟩,
  ⟨(25812, 9442, 8), 20, 0x69888809e24b4cd4c0860ac27⟩,
  ⟨(25812, 16353, 2), 20, 0x6c0c1409e26a5a45b60a6912d⟩,
  ⟨(25949, 32012, 0), 19, 0x1206691040c1304384f03026⟩,
  ⟨(25957, 20301, 0), 20, 0x6bd038ade381a080b4870b50d⟩,
  ⟨(26155, 23435, 0), 20, 0x3b54f495e34b4f05b50469110⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group20_checked : depthFiveAPCQIRepairWordsCase1Group20.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group21 : List CosetSolutionWord := [
  ⟨(26155, 23435, 2), 20, 0x6440c881e03050d3052182a08⟩,
  ⟨(26188, 18555, 5), 19, 0x348b695e50ae0682a090a08d⟩,
  ⟨(26341, 7488, 7), 20, 0x61d84809e2411243348922830⟩,
  ⟨(26380, 35075, 7), 20, 0x6c04f2a805335303352d09941⟩,
  ⟨(26429, 18467, 2), 20, 0x3c03038de35910182c305352d⟩,
  ⟨(26437, 38529, 1), 20, 0x4240e1202c81db044101411a8⟩,
  ⟨(26591, 1733, 3), 20, 0x6c0c1409e2310c43350d51161⟩,
  ⟨(26789, 1687, 2), 19, 0x21207090161a046a48b81a01⟩,
  ⟨(26789, 29152, 5), 20, 0x61d84809e2686098188882207⟩,
  ⟨(26819, 32313, 1), 19, 0x30ec595e5336014c16449144⟩,
  ⟨(26819, 32313, 5), 20, 0x3240e1182c53430584c44c027⟩,
  ⟨(26819, 32313, 9), 19, 0x30ec595e533601410c449144⟩,
  ⟨(26956, 16073, 0), 20, 0x39130011c02194d534868248b⟩,
  ⟨(27085, 32210, 4), 20, 0x61d8b695e58050d21c8a82dab⟩,
  ⟨(27389, 17844, 6), 18, 0x1706916d310e1815c54b030⟩,
  ⟨(27389, 19295, 3), 20, 0x61d84809e2310cd424305c08d⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group21_checked : depthFiveAPCQIRepairWordsCase1Group21.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group22 : List CosetSolutionWord := [
  ⟨(27389, 19295, 4), 19, 0x30ec2404f12da60a8305c08d⟩,
  ⟨(27389, 19295, 7), 20, 0x61d84809e23110a82a043408d⟩,
  ⟨(27389, 19295, 11), 19, 0x30ec2404f12dab82a043408d⟩,
  ⟨(27635, 19004, 11), 20, 0x6acac0b9e53120a23521411a9⟩,
  ⟨(27639, 13928, 3), 20, 0x69888809e2310e12412d81130⟩,
  ⟨(27639, 18991, 4), 20, 0x6c0c1409e06a8286a02d0988d⟩,
  ⟨(27821, 24035, 5), 20, 0x3b54f495e348524584e469830⟩,
  ⟨(27922, 10651, 1), 20, 0x3240e1182c305016988b81e0a⟩,
  ⟨(27922, 10651, 3), 20, 0x3240e1182c305016ada6829a7⟩,
  ⟨(28041, 404, 0), 19, 0x1daa7a4af184d0390cd22e01⟩,
  ⟨(28041, 404, 1), 20, 0x3b54f495e3099415410d22e01⟩,
  ⟨(28041, 8971, 4), 20, 0x6440e881e24060921e0b225aa⟩,
  ⟨(28041, 8971, 7), 20, 0x6440e881e24060621da8225aa⟩,
  ⟨(28041, 8971, 9), 20, 0x3b54f495e34110d3416181824⟩,
  ⟨(28129, 16160, 0), 19, 0x182d341a44915008e2a3b446⟩,
  ⟨(28157, 33546, 2), 19, 0x1daa7a4af1988854086684e1⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group22_checked : depthFiveAPCQIRepairWordsCase1Group22.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group23 : List CosetSolutionWord := [
  ⟨(28418, 40285, 8), 20, 0x6c04f2a845334cd4056d22207⟩,
  ⟨(28445, 31713, 1), 19, 0x1204391e18288e0954578510⟩,
  ⟨(28445, 31713, 8), 19, 0x282722c2b0b54d30d47728e3⟩,
  ⟨(28493, 33680, 8), 20, 0x3b54f495e36912d0ac2922601⟩,
  ⟨(28564, 22558, 7), 20, 0x3240e1182e38530405015c0ed⟩,
  ⟨(28810, 31880, 1), 19, 0x36086984f11da7225a709890⟩,
  ⟨(28810, 31880, 10), 20, 0x61d8b695e3391015c08a0ae01⟩,
  ⟨(28810, 32663, 1), 20, 0x3240e1182c0b4d04b48681c8b⟩,
  ⟨(28810, 32663, 5), 20, 0x61d84595e33353044027829b0⟩,
  ⟨(28810, 32663, 7), 20, 0x3240e1182c0b4d0405a621da6⟩,
  ⟨(28810, 32663, 11), 20, 0x4240e1202c4120609da433521⟩,
  ⟨(28955, 31784, 10), 19, 0x36086984f110ed441444402b⟩,
  ⟨(29000, 863, 0), 20, 0x891af595e5584e482c2b6a1a8⟩,
  ⟨(29266, 31878, 1), 20, 0x3b54f495e3820903356d39124⟩,
  ⟨(29266, 31878, 7), 20, 0x3b54f495e3820905856154104⟩,
  ⟨(29385, 16175, 1), 20, 0x282c09e0c09de7814ef3c5a8⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group23_checked : depthFiveAPCQIRepairWordsCase1Group23.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Part2 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase1Group16 ++
  depthFiveAPCQIRepairWordsCase1Group17 ++
  depthFiveAPCQIRepairWordsCase1Group18 ++
  depthFiveAPCQIRepairWordsCase1Group19 ++
  depthFiveAPCQIRepairWordsCase1Group20 ++
  depthFiveAPCQIRepairWordsCase1Group21 ++
  depthFiveAPCQIRepairWordsCase1Group22 ++
  depthFiveAPCQIRepairWordsCase1Group23

theorem depthFiveAPCQIRepairWordsCase1Part2_checked : depthFiveAPCQIRepairWordsCase1Part2.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase1Part2,
    depthFiveAPCQIRepairWordsCase1Group16_checked,
    depthFiveAPCQIRepairWordsCase1Group17_checked,
    depthFiveAPCQIRepairWordsCase1Group18_checked,
    depthFiveAPCQIRepairWordsCase1Group19_checked,
    depthFiveAPCQIRepairWordsCase1Group20_checked,
    depthFiveAPCQIRepairWordsCase1Group21_checked,
    depthFiveAPCQIRepairWordsCase1Group22_checked,
    depthFiveAPCQIRepairWordsCase1Group23_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
