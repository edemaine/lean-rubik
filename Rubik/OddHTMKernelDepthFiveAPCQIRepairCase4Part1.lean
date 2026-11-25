module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase4Group8 : List CosetSolutionWord := [
  ⟨(8602, 1055, 7), 19, 0x2c87801e03054d4c08a0a60a⟩,
  ⟨(8602, 22968, 1), 20, 0x4417040de35b42821d705348a⟩,
  ⟨(8606, 31466, 2), 19, 0x9e781c11219aa218290c02d⟩,
  ⟨(8788, 25708, 3), 20, 0x3c10d309e222890585aa8260b⟩,
  ⟨(8788, 25708, 4), 20, 0x69d4f495e5334d04850d43424⟩,
  ⟨(8805, 25300, 4), 20, 0x13cf0381b15b4e1220286a5a7⟩,
  ⟨(9974, 10024, 6), 20, 0x6414f5816061d44485a822424⟩,
  ⟨(10100, 2834, 2), 20, 0x3c0c1409e02194d391a682087⟩,
  ⟨(10100, 11625, 5), 18, 0x1a133544334f040de550541⟩,
  ⟨(10100, 11625, 8), 17, 0xd0a0305412458de5390e1⟩,
  ⟨(10100, 22358, 0), 19, 0x2a0b699a469c2608dc3691a7⟩,
  ⟨(10141, 33680, 6), 20, 0x3c04f29c455920b09da822c2d⟩,
  ⟨(10418, 3395, 8), 20, 0x4417040de56856d335412248a⟩,
  ⟨(10418, 11296, 2), 20, 0x3116d395e5305a969c2b0ada4⟩,
  ⟨(10433, 5776, 2), 19, 0x1c8b695e3490ed586090b60a⟩,
  ⟨(10433, 5776, 3), 19, 0x1c8b695e3434e15c08823607⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group8_checked : depthFiveAPCQIRepairWordsCase4Group8.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group9 : List CosetSolutionWord := [
  ⟨(10433, 5776, 9), 19, 0x1c8b695e349150591a923607⟩,
  ⟨(10433, 12075, 0), 20, 0x31201481e0228296a08d48504⟩,
  ⟨(10478, 9051, 3), 19, 0x9e781c110a5a45120182427⟩,
  ⟨(10478, 9051, 8), 19, 0x9e781c110a5a4385a46a48a⟩,
  ⟨(10509, 37817, 7), 19, 0x2201581e0224248188d30524⟩,
  ⟨(10721, 17991, 2), 20, 0x5b50d395e50a08d411103920b⟩,
  ⟨(10721, 19317, 3), 20, 0x4417040de381d302188881150⟩,
  ⟨(11046, 11311, 1), 19, 0x2c87801e044144311a76a207⟩,
  ⟨(11046, 36031, 11), 20, 0x3c0c1409e02282d4b48b0b60a⟩,
  ⟨(11048, 40149, 0), 20, 0x3c0513a9a569a096c08b825ab⟩,
  ⟨(11053, 12033, 0), 20, 0x13cf0381af5116169da6804e4⟩,
  ⟨(11053, 12033, 1), 20, 0x5bcf1395e3391a9685a14c141⟩,
  ⟨(11053, 12033, 6), 20, 0x5bcf1395e580504484e444130⟩,
  ⟨(11061, 35931, 2), 19, 0x2088809e2485616860969e06⟩,
  ⟨(11870, 18491, 11), 20, 0x3b8ec595e53054482da781101⟩,
  ⟨(11956, 12220, 10), 20, 0x20aa199c26912d098880c144⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group9_checked : depthFiveAPCQIRepairWordsCase4Group9.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group10 : List CosetSolutionWord := [
  ⟨(11956, 16599, 10), 18, 0x16f3c4e578cf00aa096a5a7⟩,
  ⟨(12127, 26782, 2), 20, 0x3c04c0b9e06a2080920b0a60b⟩,
  ⟨(12127, 26782, 7), 20, 0x3c04f2a8055850d341046994d⟩,
  ⟨(12280, 13019, 3), 19, 0x9e781c0f4360721a060a490⟩,
  ⟨(12328, 11041, 1), 20, 0x3c0c1409e232430234d04356d⟩,
  ⟨(12328, 11682, 6), 20, 0x4417040de3691ab82c2481e0a⟩,
  ⟨(12328, 12991, 4), 20, 0x20aa199c222e0b6a03022a01⟩,
  ⟨(12328, 12991, 5), 20, 0x4417040de3504880a88d82601⟩,
  ⟨(12628, 13233, 4), 20, 0x484cd409c06c028821a16c0ed⟩,
  ⟨(12628, 13233, 6), 19, 0x22080b4813860b13861828a0⟩,
  ⟨(13026, 10086, 7), 19, 0x9e781c0f2260a2188d49204⟩,
  ⟨(13026, 10086, 8), 18, 0x1a138de3629c48a88a24151⟩,
  ⟨(13026, 38734, 7), 20, 0x20aa199c2684cd4360623530⟩,
  ⟨(13056, 14642, 4), 20, 0x3bd038ade30b4d03288a6a201⟩,
  ⟨(13076, 14812, 6), 19, 0x3501509c071dc1785a771c8a⟩,
  ⟨(13076, 14812, 8), 19, 0x3501509c253c8a611ca0a831⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group10_checked : depthFiveAPCQIRepairWordsCase4Group10.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group11 : List CosetSolutionWord := [
  ⟨(13266, 13385, 3), 20, 0x3acac239e5491a1826066982a⟩,
  ⟨(13266, 13385, 5), 19, 0x9e781c114b50d8208d30541⟩,
  ⟨(13292, 30053, 2), 20, 0x3b8ec595e3340c4511a622c28⟩,
  ⟨(13679, 12642, 2), 20, 0x3acaf0284369a06825ab219a8⟩,
  ⟨(13973, 721, 7), 20, 0x13cf0381b1099aa09a0133604⟩,
  ⟨(13978, 11537, 1), 19, 0x9e781c11434c15b51054089⟩,
  ⟨(13978, 11537, 11), 18, 0x4f3c0e08856d4852448608⟩,
  ⟨(13978, 15857, 1), 20, 0x3acaf140455b5105b4866ac87⟩,
  ⟨(13999, 12006, 1), 19, 0x9e781c112242d3b53038609⟩,
  ⟨(14100, 13562, 7), 18, 0x4f3c0e0890eb81e04434ed⟩,
  ⟨(14100, 13834, 0), 19, 0x1de81c56f2b4300c10d585a9⟩,
  ⟨(14313, 10680, 2), 20, 0x3bd038ade50c12149206090e4⟩,
  ⟨(14313, 10680, 6), 20, 0x32da6695e5391016a48b234cd⟩,
  ⟨(14319, 11923, 1), 20, 0x4402d581e038501534d05c14d⟩,
  ⟨(14481, 30231, 8), 20, 0x3acaf128054056d304ed41130⟩,
  ⟨(14721, 38578, 0), 20, 0x3acb100d42391103b42b6a02b⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group11_checked : depthFiveAPCQIRepairWordsCase4Group11.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group12 : List CosetSolutionWord := [
  ⟨(14746, 25038, 1), 19, 0x1c8b695e333504334c481c2b⟩,
  ⟨(15107, 24823, 0), 19, 0x1c8b695e333504584cd229aa⟩,
  ⟨(15337, 7395, 4), 19, 0x1de81c56f284ca091a60a82d⟩,
  ⟨(15337, 35097, 5), 19, 0x2088809e269a060a9a909209⟩,
  ⟨(15492, 31135, 3), 20, 0x44124309c281c87586070c10d⟩,
  ⟨(15492, 31135, 10), 20, 0x44124309c23914d340878112d⟩,
  ⟨(15673, 32486, 10), 19, 0x9e781c11411446ac302352d⟩,
  ⟨(15760, 26155, 4), 17, 0x279e070448969da1440f0⟩,
  ⟨(15760, 31202, 8), 19, 0x9e781c1122e0769104691aa⟩,
  ⟨(15852, 6812, 2), 20, 0x5bcf1395e36a1a9684c181a07⟩,
  ⟨(15852, 25536, 1), 20, 0x3c10d309e06a20b0c16d5c124⟩,
  ⟨(15852, 25536, 11), 19, 0x220b8206f285a48242442488⟩,
  ⟨(15863, 35105, 0), 20, 0x4417040de3691a60adb00a88a⟩,
  ⟨(15863, 35105, 6), 20, 0x3acb1114e0335644b5615912d⟩,
  ⟨(15863, 35105, 7), 20, 0x3acb1114e0334d0435615912d⟩,
  ⟨(15863, 35105, 8), 20, 0x3acaf0404549170434cd5c10d⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group12_checked : depthFiveAPCQIRepairWordsCase4Group12.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group13 : List CosetSolutionWord := [
  ⟨(15863, 35105, 10), 20, 0x3acb1114e0334d0435613410d⟩,
  ⟨(15863, 35777, 4), 20, 0x4417040de5825a9825a62354d⟩,
  ⟨(15863, 35777, 11), 20, 0x4417040de5820292242b0c0ed⟩,
  ⟨(15936, 34764, 8), 20, 0x3acaf028436ac8b6a08609a09⟩,
  ⟨(15936, 34764, 10), 20, 0x534660a1c56aa0b81a080a890⟩,
  ⟨(15956, 32892, 8), 20, 0x3c04c0b9e0310c1511ab82c2b⟩,
  ⟨(16066, 29215, 8), 20, 0x5054c481c268606540f02412d⟩,
  ⟨(16117, 18929, 1), 19, 0x1e086984f111418189054161⟩,
  ⟨(16117, 18929, 5), 19, 0x1e086984f111505b48a2182d⟩,
  ⟨(16117, 18929, 7), 19, 0x1e086984f110e46ae01390c1⟩,
  ⟨(16117, 27161, 0), 19, 0x2088809e240550306060adb0⟩,
  ⟨(16200, 25664, 10), 18, 0xef40e2b78cc14b4900ac2a⟩,
  ⟨(16371, 7956, 1), 19, 0x6a1b8488a9cf511e723c8a⟩,
  ⟨(16391, 35486, 1), 20, 0x3c00f4b8067188b0a0303c08a⟩,
  ⟨(16391, 35486, 11), 20, 0x3916d2bc256a0898114140501⟩,
  ⟨(16657, 34052, 8), 20, 0x3c10d309e0392080aa08229b0⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group13_checked : depthFiveAPCQIRepairWordsCase4Group13.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group14 : List CosetSolutionWord := [
  ⟨(16680, 5329, 0), 19, 0x2c87801e04342622204404ed⟩,
  ⟨(16680, 30759, 2), 19, 0x10550cce14024391644852d⟩,
  ⟨(16680, 30759, 5), 20, 0x20aa199c2384f0091104b50d⟩,
  ⟨(16680, 30759, 6), 20, 0x20aa199c23854d091244852d⟩,
  ⟨(16680, 30759, 11), 20, 0x3bd038ade50b60782db04052d⟩,
  ⟨(17305, 8852, 6), 20, 0x4417040de3486065048d82490⟩,
  ⟨(17401, 22538, 3), 20, 0x3c10d309e222da66914d59170⟩,
  ⟨(17401, 22538, 9), 20, 0x69201501e022c2b6a5a13c028⟩,
  ⟨(17401, 35739, 6), 19, 0x30511382f3120a7a9e1890ee⟩,
  ⟨(17405, 23884, 5), 19, 0x9e781c11390c1699615b4e1⟩,
  ⟨(17405, 23884, 11), 19, 0x2088809e24b4d00ac2b0ac2d⟩,
  ⟨(17421, 39548, 0), 19, 0x9e781c0f225a76850124170⟩,
  ⟨(17817, 29339, 4), 19, 0x1d65781a0299a1684d04b4d0⟩,
  ⟨(17875, 12029, 8), 19, 0x1da60b4c15b528695e379226⟩,
  ⟨(18142, 29908, 1), 20, 0x3c04f1b4058188881d2141164⟩,
  ⟨(18142, 29908, 6), 20, 0x3c04f1b4058188882c8651164⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group14_checked : depthFiveAPCQIRepairWordsCase4Group14.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group15 : List CosetSolutionWord := [
  ⟨(18186, 29631, 3), 20, 0x3acb100d42391105408b8208b⟩,
  ⟨(18212, 21386, 10), 19, 0x9e781c0f684e9235416a02b⟩,
  ⟨(18365, 33385, 10), 20, 0x69d4f495e5820304414133601⟩,
  ⟨(18492, 33513, 9), 20, 0x3c0c1409e2820286a601490e4⟩,
  ⟨(18525, 36166, 8), 19, 0x9e781c112182d3c1648060a⟩,
  ⟨(18525, 37796, 8), 19, 0x1c8b695e3335043356d534e1⟩,
  ⟨(18901, 5774, 11), 19, 0x9e781c11340f0226015c141⟩,
  ⟨(18901, 10200, 7), 19, 0x1c8b695e3304ed406090b607⟩,
  ⟨(18901, 10200, 11), 19, 0x9e781c110b606540e44c029⟩,
  ⟨(19236, 4417, 10), 20, 0x3c10d309e03c130390d023608⟩,
  ⟨(19336, 30307, 0), 19, 0x9e781c110988d0b54d2182a⟩,
  ⟨(19336, 30307, 5), 19, 0x2c87801e0492090b550405ab⟩,
  ⟨(19336, 30307, 11), 19, 0x9e781c110988d0b4f009887⟩,
  ⟨(19641, 26334, 5), 19, 0x9e781c1140501221a159144⟩,
  ⟨(19641, 26334, 8), 19, 0x2c87801e2220298054458608⟩,
  ⟨(19641, 26334, 9), 19, 0x2c87801e2225a90b4ed5c089⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group15_checked : depthFiveAPCQIRepairWordsCase4Group15.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Part1 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase4Group8 ++
  depthFiveAPCQIRepairWordsCase4Group9 ++
  depthFiveAPCQIRepairWordsCase4Group10 ++
  depthFiveAPCQIRepairWordsCase4Group11 ++
  depthFiveAPCQIRepairWordsCase4Group12 ++
  depthFiveAPCQIRepairWordsCase4Group13 ++
  depthFiveAPCQIRepairWordsCase4Group14 ++
  depthFiveAPCQIRepairWordsCase4Group15

theorem depthFiveAPCQIRepairWordsCase4Part1_checked : depthFiveAPCQIRepairWordsCase4Part1.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase4Part1,
    depthFiveAPCQIRepairWordsCase4Group8_checked,
    depthFiveAPCQIRepairWordsCase4Group9_checked,
    depthFiveAPCQIRepairWordsCase4Group10_checked,
    depthFiveAPCQIRepairWordsCase4Group11_checked,
    depthFiveAPCQIRepairWordsCase4Group12_checked,
    depthFiveAPCQIRepairWordsCase4Group13_checked,
    depthFiveAPCQIRepairWordsCase4Group14_checked,
    depthFiveAPCQIRepairWordsCase4Group15_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
