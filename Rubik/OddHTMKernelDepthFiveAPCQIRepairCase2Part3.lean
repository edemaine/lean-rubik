module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase2Group24 : List CosetSolutionWord := [
  ⟨(29385, 16175, 6), 20, 0x5b8c37a1c30a0904410d5c130⟩,
  ⟨(29436, 32151, 3), 20, 0x39104809e2684ed5b4e14b48b⟩,
  ⟨(29447, 15633, 1), 20, 0x8910e7a5855342a141453a811⟩,
  ⟨(29447, 24262, 4), 19, 0x1a060a04f034d00ada43a5b0⟩,
  ⟨(30091, 19715, 7), 20, 0x409e781c110920b219a15b4e1⟩,
  ⟨(30091, 24474, 7), 20, 0x2196d395e5341704b4d023426⟩,
  ⟨(30091, 24474, 8), 20, 0x32caf14043411100a08b0c110⟩,
  ⟨(30457, 6973, 5), 20, 0x39104809e0229a9221ab690c1⟩,
  ⟨(30481, 24158, 9), 19, 0x188b695e550504822060c164⟩,
  ⟨(30677, 31713, 6), 20, 0x3c121589e034101812045b42b⟩,
  ⟨(31104, 22188, 0), 20, 0x3404f2b44568504585213c0c1⟩,
  ⟨(31297, 2560, 5), 20, 0x33d038ade36994d0b60b0b564⟩,
  ⟨(31344, 24225, 9), 20, 0x5b8c37a1c5392046a60b69c27⟩,
  ⟨(31344, 24230, 4), 19, 0x188b695e3305504c0898048a⟩,
  ⟨(31344, 24230, 10), 19, 0x188b695e3434e15c0898048a⟩,
  ⟨(31344, 39267, 10), 20, 0x33d038ade33c0c9805014b48a⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group24_checked : depthFiveAPCQIRepairWordsCase2Group24.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group25 : List CosetSolutionWord := [
  ⟨(31358, 20276, 11), 20, 0x21886809e022c903120981c30⟩,
  ⟨(31497, 37656, 2), 20, 0x33d038ade3306013b4cd22a08⟩,
  ⟨(31497, 37656, 3), 20, 0x3116d2bc254b4f0225a622829⟩,
  ⟨(31497, 37656, 9), 20, 0x3116d2bc25404e469a0a6988b⟩,
  ⟨(31593, 38625, 1), 20, 0x5b8c37a1c30a090485305b501⟩,
  ⟨(31593, 38625, 10), 20, 0x5b8c37a1c30a0904850458521⟩,
  ⟨(31936, 1215, 0), 18, 0x26218813c0280c52378d24⟩,
  ⟨(32273, 20670, 1), 20, 0x3404f2b405411616aa0b82028⟩,
  ⟨(32314, 26274, 4), 20, 0x3410d309e2699648243053570⟩,
  ⟨(32555, 39739, 7), 20, 0x32da9809e24060469c896a024⟩,
  ⟨(32555, 39739, 8), 19, 0x1c88809e24060469c880a424⟩,
  ⟨(32555, 39739, 9), 19, 0x1c88809e24b43021e086a024⟩,
  ⟨(32583, 5229, 11), 19, 0x1a086984f025a45351049141⟩,
  ⟨(32583, 15956, 5), 16, 0x9da96ac8181c6e1a60e⟩,
  ⟨(32822, 30704, 2), 20, 0x340c1409e0229ab235018288d⟩,
  ⟨(32822, 34310, 3), 20, 0x340c1409e23b6016a60669da1⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group25_checked : depthFiveAPCQIRepairWordsCase2Group25.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group26 : List CosetSolutionWord := [
  ⟨(32926, 28886, 3), 20, 0x3c121589e05b55009a016856d⟩,
  ⟨(33245, 34497, 6), 20, 0x340c1409e2385a8690c132e09⟩,
  ⟨(33253, 34024, 0), 20, 0x3411058de5535045c121405a9⟩,
  ⟨(33253, 34024, 1), 20, 0x3411058de53c12d34110485a9⟩,
  ⟨(33253, 34024, 2), 20, 0x325c7628af1ada669104821a4⟩,
  ⟨(33253, 34024, 4), 20, 0x3406a01c6c12c2d385100c028⟩,
  ⟨(33253, 34024, 11), 20, 0x590d0489e06a82b21a0122030⟩,
  ⟨(33468, 38817, 5), 20, 0x340c1409e26a5a44c0876c0c1⟩,
  ⟨(33774, 3550, 1), 19, 0x1c88809e2310e12410123524⟩,
  ⟨(34058, 28256, 3), 20, 0x434ea7a4af2b5703356d0c08a⟩,
  ⟨(34065, 2151, 2), 20, 0x3410d309e082e045057022c2d⟩,
  ⟨(34113, 20287, 0), 20, 0x31165789a01c1244408822024⟩,
  ⟨(34113, 21870, 1), 17, 0xa6a02d0c144409e401e04⟩,
  ⟨(34145, 11545, 11), 20, 0x39104595e5820282289040561⟩,
  ⟨(34145, 23921, 1), 20, 0x340513a9a5690c141161434d0⟩,
  ⟨(34145, 23921, 4), 20, 0x340513a9a5690c14c16d41170⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group26_checked : depthFiveAPCQIRepairWordsCase2Group26.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group27 : List CosetSolutionWord := [
  ⟨(34145, 23921, 9), 20, 0x340513a9a569170434c149170⟩,
  ⟨(34202, 34281, 0), 20, 0xa9c2438461208680601429b0⟩,
  ⟨(34202, 34281, 1), 19, 0x9425342d29cb00bc097adab⟩,
  ⟨(34202, 34281, 2), 20, 0x1284a685a5396017812f52026⟩,
  ⟨(34202, 34281, 5), 20, 0x22c86685044b4e41440a8ae2a⟩,
  ⟨(34204, 5407, 4), 20, 0x39104809e23052d225a4485a7⟩,
  ⟨(34332, 28435, 11), 19, 0x2da6695e3490cd44086819b0⟩,
  ⟨(34712, 27474, 5), 20, 0x3410d309e0385a709101534d0⟩,
  ⟨(34712, 27474, 6), 19, 0x1a086984f12a070a08769a01⟩,
  ⟨(34712, 38260, 5), 20, 0x340c1409e23048651101590ed⟩,
  ⟨(34712, 38260, 7), 20, 0x340c1409e06988b22e046a02a⟩,
  ⟨(34712, 38260, 8), 19, 0x1a060a04f118244b521590ed⟩,
  ⟨(34871, 16463, 10), 19, 0x21a133544334f040de5504e4⟩,
  ⟨(34905, 27748, 0), 19, 0x1a086984f110ed3054d34026⟩,
  ⟨(34905, 27748, 7), 19, 0x1a086984f110e46a20a2242b⟩,
  ⟨(35024, 8030, 3), 20, 0x22086595e509a012202881dab⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group27_checked : depthFiveAPCQIRepairWordsCase2Group27.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group28 : List CosetSolutionWord := [
  ⟨(35300, 32888, 9), 20, 0x3404f1a803534cd335300a608⟩,
  ⟨(35808, 32400, 5), 19, 0x1c88809e24056d22c8b22c90⟩,
  ⟨(36307, 492, 0), 20, 0x3410d309e0511a8241090adb0⟩,
  ⟨(36479, 5506, 6), 19, 0x5246ac880ac904396c50182⟩,
  ⟨(36505, 18991, 9), 19, 0x1c88809e2405704b49022209⟩,
  ⟨(36505, 19058, 2), 20, 0x338ec595e533601410c4490e1⟩,
  ⟨(36505, 19058, 5), 20, 0x338ec595e5584904916d40541⟩,
  ⟨(36505, 31727, 0), 20, 0x22201481e0585a8819a86a606⟩,
  ⟨(36595, 33764, 6), 19, 0x12062356d310d05c46888cc3⟩,
  ⟨(36912, 2252, 10), 19, 0x34ce809e06050482c2458608⟩,
  ⟨(36950, 16126, 10), 20, 0x590d0489e26a8305852451201⟩,
  ⟨(37080, 10507, 7), 20, 0x39104595e36982b21da86c086⟩,
  ⟨(37080, 16119, 5), 20, 0x32cb1114e033564404c159101⟩,
  ⟨(37080, 16119, 10), 20, 0x534c448de3691a60982469daa⟩,
  ⟨(37080, 26229, 8), 20, 0x3c17040de5825a9825ab68541⟩,
  ⟨(37297, 31689, 0), 20, 0x3404f1b405818888214d484cd⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group28_checked : depthFiveAPCQIRepairWordsCase2Group28.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group29 : List CosetSolutionWord := [
  ⟨(37297, 31689, 4), 19, 0x1a0278da02c0c4440d04356d⟩,
  ⟨(37297, 31689, 7), 19, 0x1a0278da02c0c444164404cd⟩,
  ⟨(37297, 31689, 8), 19, 0x1a0278da02c16d410c44b56d⟩,
  ⟨(37297, 31689, 10), 20, 0x3404f1b405818890ae07584cd⟩,
  ⟨(37337, 15982, 10), 20, 0x32caf140056ac2482da86ae06⟩,
  ⟨(37396, 26327, 0), 20, 0x21e01481e0220272411033541⟩,
  ⟨(37396, 26327, 7), 20, 0x3116d2bc256a0882355044110⟩,
  ⟨(37396, 26327, 8), 20, 0x3116d2bc256a088234ed49130⟩,
  ⟨(37396, 32229, 0), 20, 0x21c86809e080501392080ada1⟩,
  ⟨(37410, 26733, 9), 19, 0x188b695e50a02a0ada140561⟩,
  ⟨(37410, 26733, 10), 19, 0x188b695e50ae092208709830⟩,
  ⟨(37563, 19004, 4), 20, 0x699d013c0c221b0224862354d⟩,
  ⟨(37723, 4448, 3), 18, 0x16468550485011b06038a0d⟩,
  ⟨(37895, 2144, 3), 19, 0x1a060a04f0352d090f05c029⟩,
  ⟨(37895, 3487, 11), 20, 0x340c1409e03c02a09dab09828⟩,
  ⟨(37895, 14056, 2), 20, 0x3c17040de50988d0b4e46a024⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group29_checked : depthFiveAPCQIRepairWordsCase2Group29.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group30 : List CosetSolutionWord := [
  ⟨(37895, 16413, 8), 20, 0x3c02b681e05110469da868570⟩,
  ⟨(38010, 19004, 5), 20, 0x3410d309e0234c4412012194d⟩,
  ⟨(38073, 4063, 0), 19, 0x1a060a04f11c2d434860a888⟩,
  ⟨(38109, 24739, 11), 20, 0x409e781c110982d50608540e4⟩,
  ⟨(38858, 9071, 5), 20, 0x3c02b681e021d6d21e0133429⟩,
  ⟨(39260, 6573, 11), 20, 0x3c124309c2504f0440244c14d⟩,
  ⟨(39415, 6005, 11), 20, 0x3c17040de30a48809e0169a0a⟩,
  ⟨(39668, 4765, 7), 19, 0x19657814229a0b2202622486⟩,
  ⟨(39793, 9032, 1), 19, 0x2dc61bd0e1a2086a1a14c110⟩,
  ⟨(39796, 1512, 8), 17, 0x782e081bca1311a1829a9⟩,
  ⟨(39860, 40129, 3), 19, 0x188b695e5691a181a0922dab⟩,
  ⟨(39949, 18917, 1), 19, 0x1a086984f11da721a0a2242d⟩,
  ⟨(39949, 18917, 10), 19, 0x1a086984f11da7225aa2182d⟩,
  ⟨(39949, 23959, 4), 19, 0x1a060a04f12db04410d5c0e4⟩,
  ⟨(39949, 23959, 6), 19, 0x1a060a04f118244b521340e4⟩,
  ⟨(39949, 23959, 11), 19, 0x1a060a04f11824405305b544⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group30_checked : depthFiveAPCQIRepairWordsCase2Group30.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Group31 : List CosetSolutionWord := [
  ⟨(40012, 16980, 11), 18, 0x1a6781c7601a169e0782870⟩,
  ⟨(40017, 11010, 5), 18, 0x2622e0d505a92312270921⟩,
  ⟨(40017, 11010, 9), 20, 0x2188d3053040504784ee1b868⟩,
  ⟨(40080, 31713, 8), 20, 0x32cac0b9e5312070c12440609⟩,
  ⟨(40133, 24438, 6), 20, 0x33d038ade3334c13b42982030⟩,
  ⟨(40133, 24438, 11), 20, 0x32cac0b9e50a0890b52158524⟩,
  ⟨(40201, 5835, 2), 19, 0x248a8350159170301c25c089⟩,
  ⟨(40201, 7825, 5), 19, 0x188b695e50a6070ae044b427⟩,
  ⟨(40217, 10941, 7), 19, 0x21a6819a459e04815e50b50d⟩,
  ⟨(40217, 34090, 3), 20, 0x33d038ade38060b09830090f0⟩,
  ⟨(40217, 34154, 3), 20, 0x4402d501e24c0880982a0c12d⟩,
  ⟨(40308, 19418, 10), 19, 0x1a086984f110ed440e14348b⟩,
]

private theorem depthFiveAPCQIRepairWordsCase2Group31_checked : depthFiveAPCQIRepairWordsCase2Group31.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase2Part3 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase2Group24 ++
  depthFiveAPCQIRepairWordsCase2Group25 ++
  depthFiveAPCQIRepairWordsCase2Group26 ++
  depthFiveAPCQIRepairWordsCase2Group27 ++
  depthFiveAPCQIRepairWordsCase2Group28 ++
  depthFiveAPCQIRepairWordsCase2Group29 ++
  depthFiveAPCQIRepairWordsCase2Group30 ++
  depthFiveAPCQIRepairWordsCase2Group31

theorem depthFiveAPCQIRepairWordsCase2Part3_checked : depthFiveAPCQIRepairWordsCase2Part3.all (CosetSolutionWord.check ([8, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase2Part3,
    depthFiveAPCQIRepairWordsCase2Group24_checked,
    depthFiveAPCQIRepairWordsCase2Group25_checked,
    depthFiveAPCQIRepairWordsCase2Group26_checked,
    depthFiveAPCQIRepairWordsCase2Group27_checked,
    depthFiveAPCQIRepairWordsCase2Group28_checked,
    depthFiveAPCQIRepairWordsCase2Group29_checked,
    depthFiveAPCQIRepairWordsCase2Group30_checked,
    depthFiveAPCQIRepairWordsCase2Group31_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
