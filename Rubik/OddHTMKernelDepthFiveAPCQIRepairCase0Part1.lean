module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase0Group8 : List CosetSolutionWord := [
  ⟨(8602, 1055, 7), 20, 0x32c87801e03054d4c08a0a60a⟩,
  ⟨(8602, 22968, 1), 19, 0x417040de35b42821d705348a⟩,
  ⟨(8606, 31466, 2), 20, 0x309e781c11219aa218290c02d⟩,
  ⟨(8788, 25708, 3), 19, 0x417040de34056d8182a23486⟩,
  ⟨(8788, 25708, 4), 20, 0x3a21788cc0a4305b5013b4d0⟩,
  ⟨(8805, 25300, 4), 18, 0x165822068952d0a8892242d⟩,
  ⟨(9974, 10024, 6), 20, 0x82e081bc236920b22db009964⟩,
  ⟨(10100, 2834, 2), 20, 0x440c1409e02194d391a682087⟩,
  ⟨(10100, 11625, 5), 19, 0x417040de34056d82e0a685a6⟩,
  ⟨(10100, 11625, 8), 18, 0x161824305410d30de5390e1⟩,
  ⟨(10100, 22358, 0), 19, 0x21ab81a018282608dc3691a7⟩,
  ⟨(10141, 33680, 6), 20, 0x4404f29c455920b09da822c2d⟩,
  ⟨(10418, 3395, 8), 19, 0x417040de56856d335412248a⟩,
  ⟨(10418, 11296, 2), 20, 0x3916d395e5305a969c2b0ada4⟩,
  ⟨(10433, 5776, 2), 19, 0x208b695e3490ed586090b60a⟩,
  ⟨(10433, 5776, 3), 19, 0x208b695e3434e15c08823607⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group8_checked : depthFiveAPCQIRepairWordsCase0Group8.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group9 : List CosetSolutionWord := [
  ⟨(10433, 5776, 9), 19, 0x208b695e349150591a923607⟩,
  ⟨(10433, 12075, 0), 20, 0x39201481e0228296a08d48504⟩,
  ⟨(10478, 9051, 3), 19, 0x417040de30c0c1410c909db0⟩,
  ⟨(10478, 9051, 8), 18, 0x20b8206f186074b51009db0⟩,
  ⟨(10509, 37817, 7), 18, 0x201581e0224248188d30524⟩,
  ⟨(10721, 17991, 2), 19, 0x19415312070924810ed411a1⟩,
  ⟨(10721, 19317, 3), 19, 0x417040de381d302188881150⟩,
  ⟨(11046, 11311, 1), 20, 0x32c87801e044144311a76a207⟩,
  ⟨(11046, 36031, 11), 20, 0x440c1409e02282d4b48b0b60a⟩,
  ⟨(11048, 40149, 0), 19, 0x402b681e021890435644402b⟩,
  ⟨(11053, 12033, 0), 20, 0x5960881a255c087825a159201⟩,
  ⟨(11053, 12033, 1), 20, 0x485702052d5410d03c70289a1⟩,
  ⟨(11053, 12033, 6), 20, 0x5960881a253060a2243031201⟩,
  ⟨(11061, 35931, 2), 18, 0x88809e2485616860969e06⟩,
  ⟨(11870, 18491, 11), 19, 0x402d581e0505a90b564484cd⟩,
  ⟨(11956, 12220, 10), 20, 0x826043b4ed2208d2bcaa0a8e1⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group9_checked : depthFiveAPCQIRepairWordsCase0Group9.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group10 : List CosetSolutionWord := [
  ⟨(11956, 16599, 10), 20, 0x5960881a253b6014853049141⟩,
  ⟨(12127, 26782, 2), 20, 0x4404c0b9e06a2080920b0a60b⟩,
  ⟨(12127, 26782, 7), 20, 0x4404f2a8055850d341046994d⟩,
  ⟨(12280, 13019, 3), 19, 0x417040de35860669a0450489⟩,
  ⟨(12328, 11041, 1), 19, 0x40cd0a4300a90140de509da4⟩,
  ⟨(12328, 11682, 6), 19, 0x417040de3691ab82c2481e0a⟩,
  ⟨(12328, 12991, 4), 20, 0x8a008118513b4c13ada90a830⟩,
  ⟨(12328, 12991, 5), 19, 0x417040de3504880a88d82601⟩,
  ⟨(12628, 13233, 4), 20, 0x8a008118513b4c14c124511aa⟩,
  ⟨(12628, 13233, 6), 20, 0x8a008118513b4c15c0ed5c0e4⟩,
  ⟨(13026, 10086, 7), 20, 0x309e781c0f2260a2188d49204⟩,
  ⟨(13026, 10086, 8), 19, 0x4124309c058504585b03350d⟩,
  ⟨(13026, 38734, 7), 19, 0x2cb0440d11ac8d8242469930⟩,
  ⟨(13056, 14642, 4), 20, 0x43d038ade30b4d03288a6a201⟩,
  ⟨(13076, 14812, 6), 20, 0x440c1409e069a01312066c10b⟩,
  ⟨(13076, 14812, 8), 19, 0x22060a04f0356482c2d3a424⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group10_checked : depthFiveAPCQIRepairWordsCase0Group10.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group11 : List CosetSolutionWord := [
  ⟨(13266, 13385, 3), 20, 0x42cac239e5491a1826066982a⟩,
  ⟨(13266, 13385, 5), 20, 0x309e781c114b50d8208d30541⟩,
  ⟨(13292, 30053, 2), 20, 0x438ec595e3340c4511a622c28⟩,
  ⟨(13679, 12642, 2), 20, 0x42caf0284369a06825ab219a8⟩,
  ⟨(13973, 721, 7), 20, 0x4808e1182c81961412086aa01⟩,
  ⟨(13978, 11537, 1), 19, 0x1030405a80a42d50de50b48d⟩,
  ⟨(13978, 11537, 11), 19, 0x184f3c0e08856d4852448608⟩,
  ⟨(13978, 15857, 1), 20, 0x42caf140455b5105b4866ac87⟩,
  ⟨(13999, 12006, 1), 19, 0x4121589e0540c13b504685a6⟩,
  ⟨(14100, 13562, 7), 19, 0x184f3c0e0890eb81e04434ed⟩,
  ⟨(14100, 13834, 0), 18, 0x20b8206f1b4c16c0e1491aa⟩,
  ⟨(14313, 10680, 2), 20, 0x43d038ade50c12149206090e4⟩,
  ⟨(14313, 10680, 6), 20, 0x3ada6695e5391016a48b234cd⟩,
  ⟨(14319, 11923, 1), 19, 0x402d581e038501534d05c14d⟩,
  ⟨(14481, 30231, 8), 20, 0x42caf128054056d304ed41130⟩,
  ⟨(14721, 38578, 0), 20, 0x42cb100d42391103b42b6a02b⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group11_checked : depthFiveAPCQIRepairWordsCase0Group11.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group12 : List CosetSolutionWord := [
  ⟨(14746, 25038, 1), 19, 0x208b695e333504334c481c2b⟩,
  ⟨(15107, 24823, 0), 19, 0x208b695e333504584cd229aa⟩,
  ⟨(15337, 7395, 4), 19, 0x402d581e2540d00994158608⟩,
  ⟨(15337, 35097, 5), 18, 0x88809e269a060a9a909209⟩,
  ⟨(15492, 31135, 3), 19, 0x4124309c281c87586070c10d⟩,
  ⟨(15492, 31135, 10), 19, 0x4124309c23914d340878112d⟩,
  ⟨(15673, 32486, 10), 20, 0x309e781c11411446ac302352d⟩,
  ⟨(15760, 26155, 4), 19, 0x1104595e50a5b0511105b4c1⟩,
  ⟨(15760, 31202, 8), 19, 0x417040de3698270a9b0591a7⟩,
  ⟨(15852, 6812, 2), 20, 0x68a203a6216910d3852d334ef⟩,
  ⟨(15852, 25536, 1), 18, 0x20b8206f285a4821b0425a9⟩,
  ⟨(15852, 25536, 11), 18, 0x20b8206f285a48242442488⟩,
  ⟨(15863, 35105, 0), 19, 0x417040de3691a60adb00a88a⟩,
  ⟨(15863, 35105, 6), 20, 0x42cb1114e0335644b5615912d⟩,
  ⟨(15863, 35105, 7), 20, 0x42cb1114e0334d0435615912d⟩,
  ⟨(15863, 35105, 8), 20, 0x42caf0404549170434cd5c10d⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group12_checked : depthFiveAPCQIRepairWordsCase0Group12.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group13 : List CosetSolutionWord := [
  ⟨(15863, 35105, 10), 19, 0x417040de3691ab819b009c27⟩,
  ⟨(15863, 35777, 4), 19, 0x417040de5825a9825a62354d⟩,
  ⟨(15863, 35777, 11), 19, 0x417040de5820292242b0c0ed⟩,
  ⟨(15936, 34764, 8), 20, 0x42caf028436ac8b6a08609a09⟩,
  ⟨(15936, 34764, 10), 19, 0x12090ac4f1348a804cd22829⟩,
  ⟨(15956, 32892, 8), 19, 0x4124309c2804860a42682027⟩,
  ⟨(16066, 29215, 8), 19, 0x3ced14050391645c1044848f⟩,
  ⟨(16117, 18929, 1), 18, 0x20b8206f29db032e0b69c90⟩,
  ⟨(16117, 18929, 5), 17, 0x105c103794276c12142490⟩,
  ⟨(16117, 18929, 7), 17, 0x105c1037942a6c0c43b4f0⟩,
  ⟨(16117, 27161, 0), 18, 0x88809e240550306060adb0⟩,
  ⟨(16200, 25664, 10), 18, 0x10f40e2b78cc14b4900ac2a⟩,
  ⟨(16371, 7956, 1), 19, 0x3602788e9640ef3862a0a88c⟩,
  ⟨(16391, 35486, 1), 20, 0x8a008118513b570340ed3054d⟩,
  ⟨(16391, 35486, 11), 20, 0x4116d2bc256a0898114140501⟩,
  ⟨(16657, 34052, 8), 19, 0x417040de509db05b42d390cb⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group13_checked : depthFiveAPCQIRepairWordsCase0Group13.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group14 : List CosetSolutionWord := [
  ⟨(16680, 5329, 0), 19, 0x417040de34348709208091b0⟩,
  ⟨(16680, 30759, 2), 20, 0x3010550cce14024391644852d⟩,
  ⟨(16680, 30759, 5), 20, 0x3a21788ce2342b22c886ac30⟩,
  ⟨(16680, 30759, 6), 20, 0xada9834280a82b1bcab0c0cd⟩,
  ⟨(16680, 30759, 11), 20, 0x43d038ade50b60782db04052d⟩,
  ⟨(17305, 8852, 6), 19, 0x417040de3486065048d82490⟩,
  ⟨(17401, 22538, 3), 20, 0x4410d309e222da66914d59170⟩,
  ⟨(17401, 22538, 9), 20, 0x4853030dc3098260b5415b4d0⟩,
  ⟨(17401, 35739, 6), 20, 0x4808e1182e0a8260a6080c110⟩,
  ⟨(17405, 23884, 5), 20, 0x309e781c11390c1699615b4e1⟩,
  ⟨(17405, 23884, 11), 18, 0x88809e24b4d00ac2b0ac2d⟩,
  ⟨(17421, 39548, 0), 20, 0x309e781c0f225a76850124170⟩,
  ⟨(17817, 29339, 4), 19, 0x2165781a0299a1684d04b4d0⟩,
  ⟨(17875, 12029, 8), 19, 0x2486690cd4c144395e379226⟩,
  ⟨(18142, 29908, 1), 20, 0x4404f1b4058188881d2141164⟩,
  ⟨(18142, 29908, 6), 20, 0x4404f1b4058188882c8651164⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group14_checked : depthFiveAPCQIRepairWordsCase0Group14.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group15 : List CosetSolutionWord := [
  ⟨(18186, 29631, 3), 20, 0x42cb100d42391105408b8208b⟩,
  ⟨(18212, 21386, 10), 20, 0x309e781c0f684e9235416a02b⟩,
  ⟨(18365, 33385, 10), 19, 0x12092184e02e09820880c0ed⟩,
  ⟨(18492, 33513, 9), 20, 0x440c1409e2820286a601490e4⟩,
  ⟨(18525, 36166, 8), 20, 0x309e781c112182d3c1648060a⟩,
  ⟨(18525, 37796, 8), 19, 0x208b695e3335043356d534e1⟩,
  ⟨(18901, 5774, 11), 20, 0x309e781c11340f0226015c141⟩,
  ⟨(18901, 10200, 7), 19, 0x208b695e3304ed406090b607⟩,
  ⟨(18901, 10200, 11), 20, 0x309e781c110b606540e44c029⟩,
  ⟨(19236, 4417, 10), 20, 0x4410d309e03c130390d023608⟩,
  ⟨(19336, 30307, 0), 18, 0x20b8206f1860b819b03c087⟩,
  ⟨(19336, 30307, 5), 17, 0x105c10378c30305300a9b0⟩,
  ⟨(19336, 30307, 11), 17, 0x105c10378c305c10d21db0⟩,
  ⟨(19641, 26334, 5), 19, 0x402b681e022c868248b0c124⟩,
  ⟨(19641, 26334, 8), 19, 0x402b681e021a060a60b68504⟩,
  ⟨(19641, 26334, 9), 19, 0x402b681e021a0b821a60c124⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group15_checked : depthFiveAPCQIRepairWordsCase0Group15.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Part1 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase0Group8 ++
  depthFiveAPCQIRepairWordsCase0Group9 ++
  depthFiveAPCQIRepairWordsCase0Group10 ++
  depthFiveAPCQIRepairWordsCase0Group11 ++
  depthFiveAPCQIRepairWordsCase0Group12 ++
  depthFiveAPCQIRepairWordsCase0Group13 ++
  depthFiveAPCQIRepairWordsCase0Group14 ++
  depthFiveAPCQIRepairWordsCase0Group15

theorem depthFiveAPCQIRepairWordsCase0Part1_checked : depthFiveAPCQIRepairWordsCase0Part1.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase0Part1,
    depthFiveAPCQIRepairWordsCase0Group8_checked,
    depthFiveAPCQIRepairWordsCase0Group9_checked,
    depthFiveAPCQIRepairWordsCase0Group10_checked,
    depthFiveAPCQIRepairWordsCase0Group11_checked,
    depthFiveAPCQIRepairWordsCase0Group12_checked,
    depthFiveAPCQIRepairWordsCase0Group13_checked,
    depthFiveAPCQIRepairWordsCase0Group14_checked,
    depthFiveAPCQIRepairWordsCase0Group15_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
