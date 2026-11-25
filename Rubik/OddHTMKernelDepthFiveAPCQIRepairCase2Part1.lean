module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase2Group8 : List CosetSolutionWord := [
  ⟨(8602, 1055, 7), 20, 0x42c87801e03054d4c08a0a60a⟩,
  ⟨(8602, 22968, 1), 20, 0x3c17040de35b42821d705348a⟩,
  ⟨(8606, 31466, 2), 20, 0x32caf140036ae06221ab6a48a⟩,
  ⟨(8788, 25708, 3), 20, 0x3410d309e222890585aa8260b⟩,
  ⟨(8788, 25708, 4), 20, 0x5b8c37a1c5484e13920682030⟩,
  ⟨(8805, 25300, 4), 20, 0x534c448de3805aa2182968487⟩,
  ⟨(9974, 10024, 6), 20, 0x9c30505018060b795c37a4cd⟩,
  ⟨(10100, 2834, 2), 20, 0x340c1409e02194d391a682087⟩,
  ⟨(10100, 11625, 5), 19, 0x21a133544334f040de550541⟩,
  ⟨(10100, 11625, 8), 18, 0x10d0a0305412458de5390e1⟩,
  ⟨(10100, 22358, 0), 19, 0x342682c2b22c2d309c0311a7⟩,
  ⟨(10141, 33680, 6), 20, 0x3404f29c455920b09da822c2d⟩,
  ⟨(10418, 3395, 8), 20, 0x3c17040de56856d335412248a⟩,
  ⟨(10418, 11296, 2), 19, 0x116d395e5305a969c2b0ada4⟩,
  ⟨(10433, 5776, 2), 19, 0x188b695e3490ed586090b60a⟩,
  ⟨(10433, 5776, 3), 19, 0x188b695e3434e15c08823607⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group8_checked : depthFiveAPCQIRepairWordsCase2Group8.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group9 : List CosetSolutionWord := [
  ⟨(10433, 5776, 9), 19, 0x188b695e349150591a923607⟩,
  ⟨(10433, 12075, 0), 19, 0x1201481e0228296a08d48504⟩,
  ⟨(10478, 9051, 3), 20, 0x3116d2bc254b4f02182a21a0b⟩,
  ⟨(10478, 9051, 8), 20, 0x33d038ade330607684e14348b⟩,
  ⟨(10509, 37817, 7), 19, 0x1e01581e0224248188d30524⟩,
  ⟨(10721, 17991, 2), 20, 0x22086595e50a08d411103920b⟩,
  ⟨(10721, 19317, 3), 20, 0x3c17040de381d302188881150⟩,
  ⟨(11046, 11311, 1), 20, 0x42c87801e044144311a76a207⟩,
  ⟨(11046, 36031, 11), 20, 0x340c1409e02282d4b48b0b60a⟩,
  ⟨(11048, 40149, 0), 20, 0x340513a9a569a096c08b825ab⟩,
  ⟨(11053, 12033, 0), 20, 0x21c86809e243487219444c08d⟩,
  ⟨(11053, 12033, 1), 19, 0x4090218862416440de30b48d⟩,
  ⟨(11053, 12033, 6), 20, 0x5b8c37a1c30a601405303110d⟩,
  ⟨(11061, 35931, 2), 19, 0x1c88809e2485616860969e06⟩,
  ⟨(11870, 18491, 11), 20, 0x338ec595e53054482da781101⟩,
  ⟨(11956, 12220, 10), 20, 0x21a01481e2434d00a82681a0a⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group9_checked : depthFiveAPCQIRepairWordsCase2Group9.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group10 : List CosetSolutionWord := [
  ⟨(11956, 16599, 10), 20, 0x1390c8022a2c0e369e0a0c088⟩,
  ⟨(12127, 26782, 2), 20, 0x3404c0b9e06a2080920b0a60b⟩,
  ⟨(12127, 26782, 7), 20, 0x3404f2a8055850d341046994d⟩,
  ⟨(12280, 13019, 3), 20, 0x3410d309e05b4e16852d8052d⟩,
  ⟨(12328, 11041, 1), 19, 0x282d5b566685a158de509da4⟩,
  ⟨(12328, 11682, 6), 20, 0x3c17040de3691ab82c2481e0a⟩,
  ⟨(12328, 12991, 4), 20, 0x534c448de58202922426684e4⟩,
  ⟨(12328, 12991, 5), 20, 0x3c17040de3504880a88d82601⟩,
  ⟨(12628, 13233, 4), 20, 0x5b4cd2bc256a089811414052d⟩,
  ⟨(12628, 13233, 6), 20, 0x21e01481e0225a78052d34144⟩,
  ⟨(13026, 10086, 7), 20, 0x338ec809e0821a82414d48530⟩,
  ⟨(13026, 10086, 8), 19, 0x21a138de3629c48a88a24151⟩,
  ⟨(13026, 38734, 7), 20, 0x3acb0440d11ac8d8242469930⟩,
  ⟨(13056, 14642, 4), 20, 0x33d038ade30b4d03288a6a201⟩,
  ⟨(13076, 14812, 6), 20, 0x340c1409e069a01312066c10b⟩,
  ⟨(13076, 14812, 8), 19, 0x1a060a04f0356482c2d3a424⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group10_checked : depthFiveAPCQIRepairWordsCase2Group10.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group11 : List CosetSolutionWord := [
  ⟨(13266, 13385, 3), 20, 0x32cac239e5491a1826066982a⟩,
  ⟨(13266, 13385, 5), 20, 0x338ec595e5584904916d4b54d⟩,
  ⟨(13292, 30053, 2), 20, 0x338ec595e3340c4511a622c28⟩,
  ⟨(13679, 12642, 2), 20, 0x32caf0284369a06825ab219a8⟩,
  ⟨(13973, 721, 7), 20, 0x12a01834ed19c306014c40586⟩,
  ⟨(13978, 11537, 1), 20, 0x409e781c11434c15b51054089⟩,
  ⟨(13978, 11537, 11), 20, 0x32caf13405819b009a090ac8b⟩,
  ⟨(13978, 15857, 1), 20, 0x32caf140455b5105b4866ac87⟩,
  ⟨(13999, 12006, 1), 20, 0x3c121589e0540c13b504685a6⟩,
  ⟨(14100, 13562, 7), 20, 0x3404f2b4054c0c4829ab6a089⟩,
  ⟨(14100, 13834, 0), 19, 0x19e81c56f2b4300c10d585a9⟩,
  ⟨(14313, 10680, 2), 20, 0x33d038ade50c12149206090e4⟩,
  ⟨(14313, 10680, 6), 19, 0x2da6695e5391016a48b234cd⟩,
  ⟨(14319, 11923, 1), 20, 0x3c02d581e038501534d05c14d⟩,
  ⟨(14481, 30231, 8), 20, 0x32caf128054056d304ed41130⟩,
  ⟨(14721, 38578, 0), 20, 0x32cb100d42391103b42b6a02b⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group11_checked : depthFiveAPCQIRepairWordsCase2Group11.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group12 : List CosetSolutionWord := [
  ⟨(14746, 25038, 1), 19, 0x188b695e333504334c481c2b⟩,
  ⟨(15107, 24823, 0), 19, 0x188b695e333504584cd229aa⟩,
  ⟨(15337, 7395, 4), 19, 0x19e81c56f284ca091a60a82d⟩,
  ⟨(15337, 35097, 5), 19, 0x1c88809e269a060a9a909209⟩,
  ⟨(15492, 31135, 3), 20, 0x3c124309c281c87586070c10d⟩,
  ⟨(15492, 31135, 10), 20, 0x3c124309c23914d340878112d⟩,
  ⟨(15673, 32486, 10), 20, 0x409e781c11411446ac302352d⟩,
  ⟨(15760, 26155, 4), 20, 0x3404f2b4054c0c481e0b82029⟩,
  ⟨(15760, 31202, 8), 20, 0x33d038ade50b42d305043048a⟩,
  ⟨(15852, 6812, 2), 20, 0x81c9034141805a81b8694348d⟩,
  ⟨(15852, 25536, 1), 20, 0x3410d309e06a20b0c16d5c124⟩,
  ⟨(15852, 25536, 11), 19, 0x1e0b8206f285a48242442488⟩,
  ⟨(15863, 35105, 0), 20, 0x3c17040de3691a60adb00a88a⟩,
  ⟨(15863, 35105, 6), 20, 0x32cb1114e0335644b5615912d⟩,
  ⟨(15863, 35105, 7), 20, 0x32cb1114e0334d0435615912d⟩,
  ⟨(15863, 35105, 8), 20, 0x32caf0404549170434cd5c10d⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group12_checked : depthFiveAPCQIRepairWordsCase2Group12.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group13 : List CosetSolutionWord := [
  ⟨(15863, 35105, 10), 20, 0x32cb1114e0334d0435613410d⟩,
  ⟨(15863, 35777, 4), 20, 0x3c17040de5825a9825a62354d⟩,
  ⟨(15863, 35777, 11), 20, 0x3c17040de5820292242b0c0ed⟩,
  ⟨(15936, 34764, 8), 20, 0x32caf028436ac8b6a08609a09⟩,
  ⟨(15936, 34764, 10), 20, 0x392090ac4f1348a804cd22829⟩,
  ⟨(15956, 32892, 8), 20, 0x3404c0b9e0310c1511ab82c2b⟩,
  ⟨(16066, 29215, 8), 20, 0x22da72bc256c12d3052d0ac2a⟩,
  ⟨(16117, 18929, 1), 19, 0x1a086984f111418189054161⟩,
  ⟨(16117, 18929, 5), 19, 0x1a086984f111505b48a2182d⟩,
  ⟨(16117, 18929, 7), 19, 0x1a086984f110e46ae01390c1⟩,
  ⟨(16117, 27161, 0), 19, 0x1c88809e240550306060adb0⟩,
  ⟨(16200, 25664, 10), 18, 0xcf40e2b78cc14b4900ac2a⟩,
  ⟨(16371, 7956, 1), 19, 0x29b01b86961d84890ef091cf⟩,
  ⟨(16391, 35486, 1), 20, 0x3400f4b8067188b0a0303c08a⟩,
  ⟨(16391, 35486, 11), 20, 0x3116d2bc256a0898114140501⟩,
  ⟨(16657, 34052, 8), 20, 0x3410d309e0392080aa08229b0⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group13_checked : depthFiveAPCQIRepairWordsCase2Group13.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group14 : List CosetSolutionWord := [
  ⟨(16680, 5329, 0), 20, 0x32caf11c43819a88288b221aa⟩,
  ⟨(16680, 30759, 2), 20, 0x21c86809e022da82352d3348b⟩,
  ⟨(16680, 30759, 5), 20, 0x315e388a00785248114449206⟩,
  ⟨(16680, 30759, 6), 20, 0x71e066204f02e0b2408769826⟩,
  ⟨(16680, 30759, 11), 20, 0x33d038ade50b60782db04052d⟩,
  ⟨(17305, 8852, 6), 20, 0x3c17040de3486065048d82490⟩,
  ⟨(17401, 22538, 3), 20, 0x3410d309e222da66914d59170⟩,
  ⟨(17401, 22538, 9), 20, 0x338ec22caf1a83038561434c4⟩,
  ⟨(17401, 35739, 6), 20, 0x534c448de5699ab0a88809204⟩,
  ⟨(17405, 23884, 5), 20, 0x32da9809e24b4d00ac2b0ac2d⟩,
  ⟨(17405, 23884, 11), 19, 0x1c88809e24b4d00ac2b0ac2d⟩,
  ⟨(17421, 39548, 0), 20, 0x409e781c0f225a76850124170⟩,
  ⟨(17817, 29339, 4), 19, 0x1965781a0299a1684d04b4d0⟩,
  ⟨(17875, 12029, 8), 19, 0x34cd305ab82430209e2541a8⟩,
  ⟨(18142, 29908, 1), 20, 0x3404f1b4058188881d2141164⟩,
  ⟨(18142, 29908, 6), 20, 0x3404f1b4058188882c8651164⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group14_checked : depthFiveAPCQIRepairWordsCase2Group14.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group15 : List CosetSolutionWord := [
  ⟨(18186, 29631, 3), 20, 0x32cb100d42391105408b8208b⟩,
  ⟨(18212, 21386, 10), 20, 0x409e781c0f684e9235416a02b⟩,
  ⟨(18365, 33385, 10), 20, 0x5b4cd2bc254b4c4819aa69104⟩,
  ⟨(18492, 33513, 9), 20, 0x340c1409e2820286a601490e4⟩,
  ⟨(18525, 36166, 8), 20, 0x409e781c112182d3c1648060a⟩,
  ⟨(18525, 37796, 8), 19, 0x188b695e3335043356d534e1⟩,
  ⟨(18901, 5774, 11), 20, 0x3404f1a8034410d09c8882027⟩,
  ⟨(18901, 10200, 7), 19, 0x188b695e3304ed406090b607⟩,
  ⟨(18901, 10200, 11), 19, 0x2da6695e3304ed406090b607⟩,
  ⟨(19236, 4417, 10), 20, 0x3410d309e03c130390d023608⟩,
  ⟨(19336, 30307, 0), 20, 0x3116d2bc254b4f021827099ab⟩,
  ⟨(19336, 30307, 5), 20, 0x3116d2bc254b4f0220266aa09⟩,
  ⟨(19336, 30307, 11), 20, 0x3116d2bc254b4f022e0a6adab⟩,
  ⟨(19641, 26334, 5), 20, 0x3c02b681e022c868248b0c124⟩,
  ⟨(19641, 26334, 8), 20, 0x338ec595e5336014116d4b4f0⟩,
  ⟨(19641, 26334, 9), 20, 0x338ec595e5336014c0d04c150⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group15_checked : depthFiveAPCQIRepairWordsCase2Group15.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Part1 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase2Group8 ++
  depthFiveAPCQIRepairWordsCase2Group9 ++
  depthFiveAPCQIRepairWordsCase2Group10 ++
  depthFiveAPCQIRepairWordsCase2Group11 ++
  depthFiveAPCQIRepairWordsCase2Group12 ++
  depthFiveAPCQIRepairWordsCase2Group13 ++
  depthFiveAPCQIRepairWordsCase2Group14 ++
  depthFiveAPCQIRepairWordsCase2Group15

theorem depthFiveAPCQIRepairWordsCase2Part1_checked : depthFiveAPCQIRepairWordsCase2Part1.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase2Part1,
    depthFiveAPCQIRepairWordsCase2Group8_checked,
    depthFiveAPCQIRepairWordsCase2Group9_checked,
    depthFiveAPCQIRepairWordsCase2Group10_checked,
    depthFiveAPCQIRepairWordsCase2Group11_checked,
    depthFiveAPCQIRepairWordsCase2Group12_checked,
    depthFiveAPCQIRepairWordsCase2Group13_checked,
    depthFiveAPCQIRepairWordsCase2Group14_checked,
    depthFiveAPCQIRepairWordsCase2Group15_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
