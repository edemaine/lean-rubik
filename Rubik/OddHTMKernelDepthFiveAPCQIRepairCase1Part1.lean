module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase1Group8 : List CosetSolutionWord := [
  ⟨(8602, 1055, 7), 20, 0x61d84809e2535046ac282356d⟩,
  ⟨(8602, 22968, 1), 19, 0x212070901640900a08b81829⟩,
  ⟨(8606, 31466, 2), 20, 0x4240e1202e22890591103412d⟩,
  ⟨(8788, 25708, 3), 19, 0x30ec22caf1ac8b0c1212202a⟩,
  ⟨(8788, 25708, 4), 19, 0x30ec22caf19a0b6852d82487⟩,
  ⟨(8805, 25300, 4), 20, 0x61d8b695e3818905050143564⟩,
  ⟨(9974, 10024, 6), 20, 0x1bc0e3b805334900adab0a130⟩,
  ⟨(10100, 2834, 2), 20, 0x3b54f495e532a0969a0b6988d⟩,
  ⟨(10100, 11625, 5), 20, 0x4240e1202e3c124811a822c87⟩,
  ⟨(10100, 11625, 8), 19, 0x35502208d3c12458de5390e1⟩,
  ⟨(10100, 22358, 0), 17, 0xb81a018282608dc3691a7⟩,
  ⟨(10141, 33680, 6), 20, 0x3240e1182c5416182c880c029⟩,
  ⟨(10418, 3395, 8), 20, 0x6440e881e0410e982426225b0⟩,
  ⟨(10418, 11296, 2), 20, 0x7414e0c0af2c0286a1a70a824⟩,
  ⟨(10433, 5776, 2), 19, 0x348b695e3490ed586090b60a⟩,
  ⟨(10433, 5776, 3), 19, 0x348b695e3434e15c08823607⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group8_checked : depthFiveAPCQIRepairWordsCase1Group8.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group9 : List CosetSolutionWord := [
  ⟨(10433, 5776, 9), 19, 0x348b695e349150591a923607⟩,
  ⟨(10433, 12075, 0), 20, 0x3240e1182e82a0b0920921db0⟩,
  ⟨(10478, 9051, 3), 19, 0x1daa7a4af2b4c4490ed2248a⟩,
  ⟨(10478, 9051, 8), 19, 0x1daa7a4af2b4c4305a651141⟩,
  ⟨(10509, 37817, 7), 20, 0x69a01581e0224248188d30524⟩,
  ⟨(10721, 17991, 2), 20, 0x4914c2bc6e340296c14469209⟩,
  ⟨(10721, 19317, 3), 20, 0x4914c2bc6e3b42880488240c4⟩,
  ⟨(11046, 11311, 1), 20, 0x4240e1202c81db044101411a9⟩,
  ⟨(11046, 36031, 11), 19, 0x1daa7a4af29e043412d22da8⟩,
  ⟨(11048, 40149, 0), 20, 0x61d84595e55b4296ada123561⟩,
  ⟨(11053, 12033, 0), 20, 0x6ada5611cf2c0d0585a78188b⟩,
  ⟨(11053, 12033, 1), 20, 0x6ada5611cf2c1645c02a0ac8b⟩,
  ⟨(11053, 12033, 6), 20, 0x5ba0780dc3785ab21d2d5848b⟩,
  ⟨(11061, 35931, 2), 20, 0x69888809e2485616860969e06⟩,
  ⟨(11870, 18491, 11), 19, 0x30ec595e53054482da781101⟩,
  ⟨(11956, 12220, 10), 20, 0x819a8689e2304e46ac880a88a⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group9_checked : depthFiveAPCQIRepairWordsCase1Group9.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group10 : List CosetSolutionWord := [
  ⟨(11956, 16599, 10), 20, 0x2348d595e35112d410c4491a1⟩,
  ⟨(12127, 26782, 2), 20, 0x6c04c0b9e06a2080920b0a60b⟩,
  ⟨(12127, 26782, 7), 20, 0x6c04f2a8055850d341046994d⟩,
  ⟨(12280, 13019, 3), 20, 0x3b54f495e34342a09dab24130⟩,
  ⟨(12328, 11041, 1), 20, 0x6c0c1409e232430234d04356d⟩,
  ⟨(12328, 11682, 6), 20, 0x2348d595e53b4862202b68521⟩,
  ⟨(12328, 12991, 4), 20, 0x61d84595e3486092242a6a424⟩,
  ⟨(12328, 12991, 5), 20, 0x3b54f495e5484d00b42622428⟩,
  ⟨(12628, 13233, 4), 19, 0x1c44881af438ee534e1811c1⟩,
  ⟨(12628, 13233, 6), 20, 0x38891035e6540ea891d009e21⟩,
  ⟨(13026, 10086, 7), 17, 0x13b46f1b14e385e1810ee⟩,
  ⟨(13026, 10086, 8), 17, 0x13b46f1b14e23087810ee⟩,
  ⟨(13026, 38734, 7), 20, 0x3b54f495e33354d22a08685a1⟩,
  ⟨(13056, 14642, 4), 20, 0x6bd038ade30b4d03288a6a201⟩,
  ⟨(13076, 14812, 6), 20, 0x61d84809e04415022c280adab⟩,
  ⟨(13076, 14812, 8), 19, 0x2a0868dc56058472a0161150⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group10_checked : depthFiveAPCQIRepairWordsCase1Group10.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group11 : List CosetSolutionWord := [
  ⟨(13266, 13385, 3), 20, 0x3240e1182c341105343058607⟩,
  ⟨(13266, 13385, 5), 19, 0x30ec595e5584904916d4b54d⟩,
  ⟨(13292, 30053, 2), 19, 0x30ec595e3340c4511a622c28⟩,
  ⟨(13679, 12642, 2), 20, 0x6acaf0284369a06825ab219a8⟩,
  ⟨(13973, 721, 7), 20, 0x3240e1182c5410d21e0b81e01⟩,
  ⟨(13978, 11537, 1), 19, 0x3c2e131e0711e17914d89c25⟩,
  ⟨(13978, 11537, 11), 20, 0x6acaf13405819b009a090ac8b⟩,
  ⟨(13978, 15857, 1), 20, 0x6acaf140455b5105b4866ac87⟩,
  ⟨(13999, 12006, 1), 20, 0x3240e1182c810cd4b5014414d⟩,
  ⟨(14100, 13562, 7), 19, 0x300e89980240276054f09de7⟩,
  ⟨(14100, 13834, 0), 20, 0x3240e1182e0a82b0c16d3060a⟩,
  ⟨(14313, 10680, 2), 20, 0x3240e1182e09da90a9a148530⟩,
  ⟨(14313, 10680, 6), 20, 0x61d84809e0404f0234c4491aa⟩,
  ⟨(14319, 11923, 1), 20, 0x3b54f495e34b60b2208869130⟩,
  ⟨(14481, 30231, 8), 20, 0x3240e1182c234c16c1215b428⟩,
  ⟨(14721, 38578, 0), 20, 0x6acb100d42391103b42b6a02b⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group11_checked : depthFiveAPCQIRepairWordsCase1Group11.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group12 : List CosetSolutionWord := [
  ⟨(14746, 25038, 1), 19, 0x348b695e333504334c481c2b⟩,
  ⟨(15107, 24823, 0), 19, 0x348b695e333504584cd229aa⟩,
  ⟨(15337, 7395, 4), 19, 0x1920708c17242d4b5045860a⟩,
  ⟨(15337, 35097, 5), 19, 0x11480b4d0305043394e13c48⟩,
  ⟨(15492, 31135, 3), 20, 0x3240e1182c392092352d43430⟩,
  ⟨(15492, 31135, 10), 20, 0x3b54f495e3825a869a06691ab⟩,
  ⟨(15673, 32486, 10), 20, 0x3b54f495e34412d305418188d⟩,
  ⟨(15760, 26155, 4), 19, 0x300e899805120a23c8f09dea⟩,
  ⟨(15760, 31202, 8), 20, 0x61d8b695e5585043052121c8d⟩,
  ⟨(15852, 6812, 2), 20, 0x61d84809e0811304917040609⟩,
  ⟨(15852, 25536, 1), 20, 0x6c10d309e06a20b0c16d5c124⟩,
  ⟨(15852, 25536, 11), 20, 0x39130011c2828280a4304416d⟩,
  ⟨(15863, 35105, 0), 20, 0x2348d595e53b48b6a20b0c130⟩,
  ⟨(15863, 35105, 6), 20, 0x3c03038de5486018242b6a489⟩,
  ⟨(15863, 35105, 7), 20, 0x6acb1114e0334d0435615912d⟩,
  ⟨(15863, 35105, 8), 20, 0x3c03038de544090226066a489⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group12_checked : depthFiveAPCQIRepairWordsCase1Group12.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group13 : List CosetSolutionWord := [
  ⟨(15863, 35105, 10), 20, 0x6acb1114e0334d0435613410d⟩,
  ⟨(15863, 35777, 4), 20, 0x3b54f495e54416d240860a489⟩,
  ⟨(15863, 35777, 11), 20, 0x61d84595e3440896a60a0a5b0⟩,
  ⟨(15936, 34764, 8), 20, 0x6acaf028436ac8b6a08609a09⟩,
  ⟨(15936, 34764, 10), 20, 0x4914c2bc6e0adab6a2070b564⟩,
  ⟨(15956, 32892, 8), 20, 0x61d8b695e34402b82c276a207⟩,
  ⟨(16066, 29215, 8), 20, 0x4240e1202c222096848969e06⟩,
  ⟨(16117, 18929, 1), 20, 0x3b54f495e3820903356d50521⟩,
  ⟨(16117, 18929, 5), 20, 0x3b54f495e38209033510504c1⟩,
  ⟨(16117, 18929, 7), 20, 0x3b54f495e382090585043b561⟩,
  ⟨(16117, 27161, 0), 20, 0x61d84595e331101434866a60a⟩,
  ⟨(16200, 25664, 10), 20, 0x61d84595e34b427091a8821a6⟩,
  ⟨(16371, 7956, 1), 18, 0x14d1b86981e215054c3c14c⟩,
  ⟨(16391, 35486, 1), 20, 0x3b54f495e5484d00b42b6a606⟩,
  ⟨(16391, 35486, 11), 20, 0x6916d2bc256a0898114140501⟩,
  ⟨(16657, 34052, 8), 20, 0x6c10d309e0392080aa08229b0⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group13_checked : depthFiveAPCQIRepairWordsCase1Group13.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group14 : List CosetSolutionWord := [
  ⟨(16680, 5329, 0), 20, 0x3b54f495e3304f05b52153604⟩,
  ⟨(16680, 30759, 2), 20, 0x6440e881e24060869c8b6a20a⟩,
  ⟨(16680, 30759, 5), 20, 0x3b54f495e34c1303356469824⟩,
  ⟨(16680, 30759, 6), 20, 0x6440e881e24060b69c29225a7⟩,
  ⟨(16680, 30759, 11), 20, 0x61d84595e35048621c900c12d⟩,
  ⟨(17305, 8852, 6), 20, 0x61d84595e539110325b0304d0⟩,
  ⟨(17401, 22538, 3), 20, 0x61d8b695e55b4e45b42724124⟩,
  ⟨(17401, 22538, 9), 20, 0x3b54f495e5585a66aa086a1aa⟩,
  ⟨(17401, 35739, 6), 20, 0x61d84595e348501691a881e04⟩,
  ⟨(17405, 23884, 5), 20, 0x6ada9809e24b4d00ac2b0ac2d⟩,
  ⟨(17405, 23884, 11), 20, 0x69888809e24b4d00ac2b0ac2d⟩,
  ⟨(17421, 39548, 0), 20, 0x6440c881e221a078220981886⟩,
  ⟨(17817, 29339, 4), 19, 0x3565781a0299a1684d04b4d0⟩,
  ⟨(17875, 12029, 8), 19, 0x18305b48821881309e2541a8⟩,
  ⟨(18142, 29908, 1), 19, 0x30ec2404f1188b09c8d311a1⟩,
  ⟨(18142, 29908, 6), 20, 0x61d84809e25b4c142604591a1⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group14_checked : depthFiveAPCQIRepairWordsCase1Group14.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group15 : List CosetSolutionWord := [
  ⟨(18186, 29631, 3), 20, 0x3b54f495e30ac280b52d59101⟩,
  ⟨(18212, 21386, 10), 20, 0x73cee789e2490c14348781130⟩,
  ⟨(18365, 33385, 10), 19, 0x448d889e24b4f0310c44b510⟩,
  ⟨(18492, 33513, 9), 20, 0x61d8b695e5391443049009a09⟩,
  ⟨(18525, 36166, 8), 20, 0x3b54f495e309d7021a0923544⟩,
  ⟨(18525, 37796, 8), 19, 0x348b695e3335043356d534e1⟩,
  ⟨(18901, 5774, 11), 19, 0x3a005380f29e071286d01c2d⟩,
  ⟨(18901, 10200, 7), 19, 0x348b695e3304ed406090b607⟩,
  ⟨(18901, 10200, 11), 20, 0x61d8b695e30ae0a6850a6ac30⟩,
  ⟨(19236, 4417, 10), 20, 0x6c10d309e03c130390d023608⟩,
  ⟨(19336, 30307, 0), 19, 0x1daa7a4af2b50a09890410e4⟩,
  ⟨(19336, 30307, 5), 19, 0x1daa7a4af2b4c4305a96a124⟩,
  ⟨(19336, 30307, 11), 19, 0x1daa7a4af2b4c4305a6510e4⟩,
  ⟨(19641, 26334, 5), 20, 0x3240e1182c534305856d4920a⟩,
  ⟨(19641, 26334, 8), 19, 0x30ec595e5336014116d4b4f0⟩,
  ⟨(19641, 26334, 9), 19, 0x30ec595e5336014c0d04c150⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group15_checked : depthFiveAPCQIRepairWordsCase1Group15.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Part1 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase1Group8 ++
  depthFiveAPCQIRepairWordsCase1Group9 ++
  depthFiveAPCQIRepairWordsCase1Group10 ++
  depthFiveAPCQIRepairWordsCase1Group11 ++
  depthFiveAPCQIRepairWordsCase1Group12 ++
  depthFiveAPCQIRepairWordsCase1Group13 ++
  depthFiveAPCQIRepairWordsCase1Group14 ++
  depthFiveAPCQIRepairWordsCase1Group15

theorem depthFiveAPCQIRepairWordsCase1Part1_checked : depthFiveAPCQIRepairWordsCase1Part1.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase1Part1,
    depthFiveAPCQIRepairWordsCase1Group8_checked,
    depthFiveAPCQIRepairWordsCase1Group9_checked,
    depthFiveAPCQIRepairWordsCase1Group10_checked,
    depthFiveAPCQIRepairWordsCase1Group11_checked,
    depthFiveAPCQIRepairWordsCase1Group12_checked,
    depthFiveAPCQIRepairWordsCase1Group13_checked,
    depthFiveAPCQIRepairWordsCase1Group14_checked,
    depthFiveAPCQIRepairWordsCase1Group15_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
