module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase3Group8 : List CosetSolutionWord := [
  ⟨(8602, 1055, 7), 20, 0x6a024489e06a1a82402d3ac89⟩,
  ⟨(8602, 22968, 1), 20, 0x38de53c031340e14c0d0485ab⟩,
  ⟨(8606, 31466, 2), 20, 0x3b46f1b4f10c0eb22604684d0⟩,
  ⟨(8788, 25708, 3), 20, 0xc10d309e222890585aa8260b⟩,
  ⟨(8788, 25708, 4), 20, 0x53428810ed2202b1380b340ed⟩,
  ⟨(8805, 25300, 4), 20, 0xc520581c672a0b235646a1a9⟩,
  ⟨(9974, 10024, 6), 20, 0x69c43381e56ac26805413a5b0⟩,
  ⟨(10100, 2834, 2), 20, 0x3b46f1b4ef4408a0a1a43348b⟩,
  ⟨(10100, 11625, 5), 20, 0xc10d309e221c2d3402a221a6⟩,
  ⟨(10100, 11625, 8), 19, 0x5502208d3c12458de5390e1⟩,
  ⟨(10100, 22358, 0), 19, 0x5ab81a018282608dc3691a7⟩,
  ⟨(10141, 33680, 6), 20, 0x3b46f1b4f169a06219aa240e4⟩,
  ⟨(10418, 3395, 8), 20, 0x69c43381e36c0d04114d3116d⟩,
  ⟨(10418, 11296, 2), 20, 0x3b46f1c14f510c18202680544⟩,
  ⟨(10433, 5776, 2), 19, 0x48b695e3490ed586090b60a⟩,
  ⟨(10433, 5776, 3), 19, 0x48b695e3434e15c08823607⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group8_checked : depthFiveAPCQIRepairWordsCase3Group8.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group9 : List CosetSolutionWord := [
  ⟨(10433, 5776, 9), 19, 0x48b695e349150591a923607⟩,
  ⟨(10433, 12075, 0), 19, 0x5e81c56f19da4304d03060b⟩,
  ⟨(10478, 9051, 3), 20, 0x3b46f1c14f222070c08922c29⟩,
  ⟨(10478, 9051, 8), 20, 0x3b46f1b4f149204699b009a09⟩,
  ⟨(10509, 37817, 7), 20, 0x3b46f1c14f406062288909886⟩,
  ⟨(10721, 17991, 2), 19, 0x1da378e0a7a0296a4870a488⟩,
  ⟨(10721, 19317, 3), 20, 0x38de53c03141101404ed3c090⟩,
  ⟨(11046, 11311, 1), 19, 0x35012244f0350d4c02d225a8⟩,
  ⟨(11046, 36031, 11), 20, 0x3b46f1b4f10c1444920b0b60b⟩,
  ⟨(11048, 40149, 0), 20, 0x3b46f1b4f13410a234c46adb0⟩,
  ⟨(11053, 12033, 0), 19, 0x2da96ae048220130de30b48d⟩,
  ⟨(11053, 12033, 1), 18, 0x1646ac8d2354158de30b48d⟩,
  ⟨(11053, 12033, 6), 20, 0x711a2706223860909a0821db0⟩,
  ⟨(11061, 35931, 2), 19, 0x1da378da78920681964404cd⟩,
  ⟨(11870, 18491, 11), 20, 0xb8ec595e53054482da781101⟩,
  ⟨(11956, 12220, 10), 20, 0x82c868283009a012b84d28141⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group9_checked : depthFiveAPCQIRepairWordsCase3Group9.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group10 : List CosetSolutionWord := [
  ⟨(11956, 16599, 10), 19, 0x40f06a087811a61bcad4408d⟩,
  ⟨(12127, 26782, 2), 20, 0x3b46f1b4f16a0246910a6a086⟩,
  ⟨(12127, 26782, 7), 20, 0x3b46f1b4f169941240266a086⟩,
  ⟨(12280, 13019, 3), 20, 0xc10d309e05b4e16852d8052d⟩,
  ⟨(12328, 11041, 1), 20, 0x38de53b48f5b601584866a430⟩,
  ⟨(12328, 11682, 6), 20, 0x6a024489e021e066ac8d54161⟩,
  ⟨(12328, 12991, 4), 20, 0x38de53b49169d245060121830⟩,
  ⟨(12328, 12991, 5), 19, 0x1c6f29da48b4cd3b42d82c30⟩,
  ⟨(12628, 13233, 4), 20, 0x38de53b4916ac2a23424311aa⟩,
  ⟨(12628, 13233, 6), 19, 0x1c6f29da47a1a78111023487⟩,
  ⟨(13026, 10086, 7), 18, 0xed08de3629c70b8e169c31⟩,
  ⟨(13026, 10086, 8), 18, 0xed08de3629c48a82469c31⟩,
  ⟨(13026, 38734, 7), 20, 0x629cf380e08a1a92414d50606⟩,
  ⟨(13056, 14642, 4), 20, 0x38de53b48f2402881da432824⟩,
  ⟨(13076, 14812, 6), 20, 0xc0c1409e069a01312066c10b⟩,
  ⟨(13076, 14812, 8), 19, 0x6060a04f0356482c2d3a424⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group10_checked : depthFiveAPCQIRepairWordsCase3Group10.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group11 : List CosetSolutionWord := [
  ⟨(13266, 13385, 3), 20, 0xacac239e5491a1826066982a⟩,
  ⟨(13266, 13385, 5), 20, 0xb8ec595e5584904916d4b54d⟩,
  ⟨(13292, 30053, 2), 20, 0xb8ec595e3340c4511a622c28⟩,
  ⟨(13679, 12642, 2), 20, 0x3b46f1c14f304c4441014c089⟩,
  ⟨(13973, 721, 7), 20, 0x6808f3c0e041207822080b564⟩,
  ⟨(13978, 11537, 1), 19, 0x35012244f012086a1414b609⟩,
  ⟨(13978, 11537, 11), 20, 0xacaf13405819b009a090ac8b⟩,
  ⟨(13978, 15857, 1), 20, 0x3b46f1b4ef2356469a070a1a7⟩,
  ⟨(13999, 12006, 1), 20, 0x8286e11d821c0e4821446a5a6⟩,
  ⟨(14100, 13562, 7), 20, 0xc04f2b4054c0c4829ab6a089⟩,
  ⟨(14100, 13834, 0), 19, 0x5e81c56f2b4300c10d585a9⟩,
  ⟨(14313, 10680, 2), 20, 0xbd038ade50c12149206090e4⟩,
  ⟨(14313, 10680, 6), 20, 0x95e588a00891a13110d48550⟩,
  ⟨(14319, 11923, 1), 19, 0x1da378e0a8a02d440ed48570⟩,
  ⟨(14481, 30231, 8), 20, 0x3b46f1b4ef5b4c169e016c0ca⟩,
  ⟨(14721, 38578, 0), 20, 0xacb100d42391103b42b6a02b⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group11_checked : depthFiveAPCQIRepairWordsCase3Group11.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group12 : List CosetSolutionWord := [
  ⟨(14746, 25038, 1), 19, 0x48b695e333504334c481c2b⟩,
  ⟨(15107, 24823, 0), 19, 0x48b695e333504584cd229aa⟩,
  ⟨(15337, 7395, 4), 20, 0x3b46f1b4f1225a78202923487⟩,
  ⟨(15337, 35097, 5), 20, 0x9888809e269a060a9a909209⟩,
  ⟨(15492, 31135, 3), 20, 0x6808f3c0e04c0270a609685a4⟩,
  ⟨(15492, 31135, 10), 20, 0x3b46f1c1516a1a13b5100b544⟩,
  ⟨(15673, 32486, 10), 20, 0x3b46f1b4ef221a82208d2202b⟩,
  ⟨(15760, 26155, 4), 20, 0x3b46f1c14f0b4d05b5614c150⟩,
  ⟨(15760, 31202, 8), 20, 0x3b46f1b4f13342782606219aa⟩,
  ⟨(15852, 6812, 2), 19, 0x15c563ce36858761de750486⟩,
  ⟨(15852, 25536, 1), 20, 0x38de53c0316982d0c0865b52d⟩,
  ⟨(15852, 25536, 11), 20, 0x38de53b491699a4384ed2356d⟩,
  ⟨(15863, 35105, 0), 20, 0x6a024489e04053009c2623550⟩,
  ⟨(15863, 35105, 6), 20, 0xacb1114e0335644b5615912d⟩,
  ⟨(15863, 35105, 7), 20, 0xacb1114e0334d0435615912d⟩,
  ⟨(15863, 35105, 8), 20, 0xacaf0404549170434cd5c10d⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group12_checked : depthFiveAPCQIRepairWordsCase3Group12.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group13 : List CosetSolutionWord := [
  ⟨(15863, 35105, 10), 20, 0xacb1114e0334d0435613410d⟩,
  ⟨(15863, 35777, 4), 19, 0x1c6f29da48b4cd5408d81a04⟩,
  ⟨(15863, 35777, 11), 19, 0x1c6f29da48b5613860122e04⟩,
  ⟨(15936, 34764, 8), 20, 0x3b46f1c14f5c0cd4c12d44088⟩,
  ⟨(15936, 34764, 10), 20, 0x3b46f1c14f5c16149121411a9⟩,
  ⟨(15956, 32892, 8), 20, 0xc04c0b9e0310c1511ab82c2b⟩,
  ⟨(16066, 29215, 8), 20, 0x3b46f1b4f12350d4c12151207⟩,
  ⟨(16117, 18929, 1), 19, 0x6086984f111418189054161⟩,
  ⟨(16117, 18929, 5), 19, 0x6086984f111505b48a2182d⟩,
  ⟨(16117, 18929, 7), 20, 0x3b46f1b4ef5c026234c45c026⟩,
  ⟨(16117, 27161, 0), 20, 0x9888809e240550306060adb0⟩,
  ⟨(16200, 25664, 10), 20, 0x3b46f1c1510b5013c16433609⟩,
  ⟨(16371, 7956, 1), 19, 0x34ed1bc66729ca61e018aa2a⟩,
  ⟨(16391, 35486, 1), 20, 0x38de53c0313c1503054d5c087⟩,
  ⟨(16391, 35486, 11), 20, 0x38de53b4916ac270c0245c087⟩,
  ⟨(16657, 34052, 8), 20, 0x38de53c02f09c28685414c08b⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group13_checked : depthFiveAPCQIRepairWordsCase3Group13.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group14 : List CosetSolutionWord := [
  ⟨(16680, 5329, 0), 20, 0xacaf11c43819a88288b221aa⟩,
  ⟨(16680, 30759, 2), 20, 0x3b46f1c14f4060a6a6012208b⟩,
  ⟨(16680, 30759, 5), 20, 0x38de53b491384e46ae0139164⟩,
  ⟨(16680, 30759, 6), 20, 0x3b46f1c14f4060a6a08d8248b⟩,
  ⟨(16680, 30759, 11), 20, 0x3b46f1c14f340276c086825a6⟩,
  ⟨(17305, 8852, 6), 18, 0x3022e0822904781c289124⟩,
  ⟨(17401, 22538, 3), 20, 0xc10d309e222da66914d59170⟩,
  ⟨(17401, 22538, 9), 20, 0x6808f3b545405646860869da8⟩,
  ⟨(17401, 35739, 6), 20, 0x3b46f1b4ef0a08881827810f0⟩,
  ⟨(17405, 23884, 5), 20, 0xada9809e24b4d00ac2b0ac2d⟩,
  ⟨(17405, 23884, 11), 20, 0x9888809e24b4d00ac2b0ac2d⟩,
  ⟨(17421, 39548, 0), 20, 0x629cf380e0899aa82c866c150⟩,
  ⟨(17817, 29339, 4), 19, 0x565781a0299a1684d04b4d0⟩,
  ⟨(17875, 12029, 8), 18, 0x1aa0a4880b54668de379226⟩,
  ⟨(18142, 29908, 1), 20, 0xc04f1b4058188881d2141164⟩,
  ⟨(18142, 29908, 6), 20, 0xc04f1b4058188882c8651164⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group14_checked : depthFiveAPCQIRepairWordsCase3Group14.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Group15 : List CosetSolutionWord := [
  ⟨(18186, 29631, 3), 20, 0xacb100d42391105408b8208b⟩,
  ⟨(18212, 21386, 10), 20, 0x3b46f1b4ef0a208804890988b⟩,
  ⟨(18365, 33385, 10), 20, 0x38de53b48f334896a9a481a0b⟩,
  ⟨(18492, 33513, 9), 20, 0xc0c1409e2820286a601490e4⟩,
  ⟨(18525, 36166, 8), 20, 0x3b46f1b4ef4410d820876ada1⟩,
  ⟨(18525, 37796, 8), 19, 0x48b695e3335043356d534e1⟩,
  ⟨(18901, 5774, 11), 19, 0x3c0c0ba0072a270b8ec23c8c⟩,
  ⟨(18901, 10200, 7), 19, 0x48b695e3304ed406090b607⟩,
  ⟨(18901, 10200, 11), 19, 0x565605cf1a1a68248b0adaa⟩,
  ⟨(19236, 4417, 10), 19, 0x1c6f29da48b52d5342d234c1⟩,
  ⟨(19336, 30307, 0), 20, 0x3b46f1b4f10b4244060623509⟩,
  ⟨(19336, 30307, 5), 20, 0x3b46f1b4f169c9021a015c02a⟩,
  ⟨(19336, 30307, 11), 20, 0x3b46f1c14f222070c0886ae08⟩,
  ⟨(19641, 26334, 5), 20, 0x6982668566690e1705c270101⟩,
  ⟨(19641, 26334, 8), 20, 0xb8ec595e5336014116d4b4f0⟩,
  ⟨(19641, 26334, 9), 20, 0xb8ec595e5336014c0d04c150⟩,
]

private theorem depthFiveAPCQIRepairWordsCase3Group15_checked : depthFiveAPCQIRepairWordsCase3Group15.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase3Part1 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase3Group8 ++
  depthFiveAPCQIRepairWordsCase3Group9 ++
  depthFiveAPCQIRepairWordsCase3Group10 ++
  depthFiveAPCQIRepairWordsCase3Group11 ++
  depthFiveAPCQIRepairWordsCase3Group12 ++
  depthFiveAPCQIRepairWordsCase3Group13 ++
  depthFiveAPCQIRepairWordsCase3Group14 ++
  depthFiveAPCQIRepairWordsCase3Group15

theorem depthFiveAPCQIRepairWordsCase3Part1_checked : depthFiveAPCQIRepairWordsCase3Part1.all (CosetSolutionWord.check ([1, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase3Part1,
    depthFiveAPCQIRepairWordsCase3Group8_checked,
    depthFiveAPCQIRepairWordsCase3Group9_checked,
    depthFiveAPCQIRepairWordsCase3Group10_checked,
    depthFiveAPCQIRepairWordsCase3Group11_checked,
    depthFiveAPCQIRepairWordsCase3Group12_checked,
    depthFiveAPCQIRepairWordsCase3Group13_checked,
    depthFiveAPCQIRepairWordsCase3Group14_checked,
    depthFiveAPCQIRepairWordsCase3Group15_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
