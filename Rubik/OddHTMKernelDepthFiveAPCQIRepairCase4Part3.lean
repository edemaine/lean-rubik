module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase4Group24 : List CosetSolutionWord := [
  ⟨(29385, 16175, 6), 20, 0x5bcf1395e3391a9685a14c0e4⟩,
  ⟨(29436, 32151, 3), 20, 0x41104809e2684ed5b4e14b48b⟩,
  ⟨(29447, 15633, 1), 20, 0x5bcf1395e5684e469c8b22e01⟩,
  ⟨(29447, 24262, 4), 19, 0x1e060a04f034d00ada43a5b0⟩,
  ⟨(30091, 19715, 7), 19, 0x9e781c110920b219a15b4e1⟩,
  ⟨(30091, 24474, 7), 20, 0x5b4ed395e55916444161811ab⟩,
  ⟨(30091, 24474, 8), 19, 0x2c87801e224170584e16c170⟩,
  ⟨(30457, 6973, 5), 20, 0x41104809e0229a9221ab690c1⟩,
  ⟨(30481, 24158, 9), 19, 0x1c8b695e550504822060c164⟩,
  ⟨(30677, 31713, 6), 20, 0x44121589e034101812045b42b⟩,
  ⟨(31104, 22188, 0), 19, 0x9e781c11340cd405213b428⟩,
  ⟨(31297, 2560, 5), 20, 0x3bd038ade36994d0b60b0b564⟩,
  ⟨(31344, 24225, 9), 20, 0x13cf0381b121a060a0886a08d⟩,
  ⟨(31344, 24230, 4), 19, 0x1c8b695e3305504c0898048a⟩,
  ⟨(31344, 24230, 10), 19, 0x1c8b695e3434e15c0898048a⟩,
  ⟨(31344, 39267, 10), 19, 0x402d334c483564681c082da1⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group24_checked : depthFiveAPCQIRepairWordsCase4Group24.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group25 : List CosetSolutionWord := [
  ⟨(31358, 20276, 11), 20, 0x20aa199c06a5a14414d0c08d⟩,
  ⟨(31497, 37656, 2), 19, 0x2c87801e043488240f0405a6⟩,
  ⟨(31497, 37656, 3), 19, 0x9e781c110a02d5349022607⟩,
  ⟨(31497, 37656, 9), 19, 0x9e781c1109a043b48668487⟩,
  ⟨(31593, 38625, 1), 20, 0x13cf0381af384d009c26240ed⟩,
  ⟨(31593, 38625, 10), 20, 0x13cf0381af384d00a8860b54d⟩,
  ⟨(31936, 1215, 0), 19, 0x1826218813c0280c52378d24⟩,
  ⟨(32273, 20670, 1), 17, 0x279e070448809c30410e4⟩,
  ⟨(32314, 26274, 4), 20, 0x3c10d309e2699648243053570⟩,
  ⟨(32555, 39739, 7), 20, 0x3ada9809e24060469c896a024⟩,
  ⟨(32555, 39739, 8), 19, 0x2088809e24060469c880a424⟩,
  ⟨(32555, 39739, 9), 19, 0x2088809e24b43021e086a024⟩,
  ⟨(32583, 5229, 11), 19, 0x9e781c110a5a4804f044027⟩,
  ⟨(32583, 15956, 5), 17, 0x609da96ac8181c6e1a60e⟩,
  ⟨(32822, 30704, 2), 20, 0x3c0c1409e0229ab235018288d⟩,
  ⟨(32822, 34310, 3), 20, 0x3c0c1409e23b6016a60669da1⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group25_checked : depthFiveAPCQIRepairWordsCase4Group25.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group26 : List CosetSolutionWord := [
  ⟨(32926, 28886, 3), 20, 0x44121589e05b55009a016856d⟩,
  ⟨(33245, 34497, 6), 20, 0x3c0c1409e2385a8690c132e09⟩,
  ⟨(33253, 34024, 0), 20, 0x3c11058de5535045c121405a9⟩,
  ⟨(33253, 34024, 1), 20, 0x3c11058de53c12d34110485a9⟩,
  ⟨(33253, 34024, 2), 19, 0x10550cce1342d5b4280a207⟩,
  ⟨(33253, 34024, 4), 19, 0x10550cce134d00a48a0c08b⟩,
  ⟨(33253, 34024, 11), 19, 0x10550cce1342d311a9221aa⟩,
  ⟨(33468, 38817, 5), 20, 0x3c0c1409e26a5a44c0876c0c1⟩,
  ⟨(33774, 3550, 1), 19, 0x2088809e2310e12410123524⟩,
  ⟨(34058, 28256, 3), 20, 0x20aa199c0385a14c121805a9⟩,
  ⟨(34065, 2151, 2), 20, 0x3c10d309e082e045057022c2d⟩,
  ⟨(34113, 20287, 0), 20, 0x5bcf1395e5311a133606240c1⟩,
  ⟨(34113, 21870, 1), 18, 0x1466a02d0c144409e401e04⟩,
  ⟨(34145, 11545, 11), 20, 0x41104595e5820282289040561⟩,
  ⟨(34145, 23921, 1), 20, 0x3c0513a9a5690c141161434d0⟩,
  ⟨(34145, 23921, 4), 20, 0x3c0513a9a5690c14c16d41170⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group26_checked : depthFiveAPCQIRepairWordsCase4Group26.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group27 : List CosetSolutionWord := [
  ⟨(34145, 23921, 9), 20, 0x3c0513a9a569170434c149170⟩,
  ⟨(34202, 34281, 0), 20, 0x20aa199c06c12481a01510f0⟩,
  ⟨(34202, 34281, 1), 20, 0x20aa199c06c10d22da481c87⟩,
  ⟨(34202, 34281, 2), 20, 0x20aa199c2699aa699a80c124⟩,
  ⟨(34202, 34281, 5), 19, 0x34ea7a4af1850d336072248b⟩,
  ⟨(34204, 5407, 4), 19, 0x9e781c1143486099b043428⟩,
  ⟨(34332, 28435, 11), 19, 0x9e781c11222013850d391a8⟩,
  ⟨(34712, 27474, 5), 20, 0x3c10d309e0385a709101534d0⟩,
  ⟨(34712, 27474, 6), 19, 0x1e086984f12a070a08769a01⟩,
  ⟨(34712, 38260, 5), 20, 0x3c0c1409e23048651101590ed⟩,
  ⟨(34712, 38260, 7), 20, 0x3c0c1409e06988b22e046a02a⟩,
  ⟨(34712, 38260, 8), 19, 0x1e060a04f118244b521590ed⟩,
  ⟨(34871, 16463, 10), 18, 0x2b0a08d485104c06e13460⟩,
  ⟨(34905, 27748, 0), 19, 0x1e086984f110ed3054d34026⟩,
  ⟨(34905, 27748, 7), 19, 0x1e086984f110e46a20a2242b⟩,
  ⟨(35024, 8030, 3), 20, 0x13cf0381b10994182a066a604⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group27_checked : depthFiveAPCQIRepairWordsCase4Group27.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group28 : List CosetSolutionWord := [
  ⟨(35300, 32888, 9), 20, 0x3c04f1a803534cd335300a608⟩,
  ⟨(35808, 32400, 5), 19, 0x2088809e24056d22c8b22c90⟩,
  ⟨(36307, 492, 0), 20, 0x3c10d309e0511a8241090adb0⟩,
  ⟨(36479, 5506, 6), 18, 0xef40e2b78ce169208091b0⟩,
  ⟨(36505, 18991, 9), 19, 0x2088809e2405704b49022209⟩,
  ⟨(36505, 19058, 2), 19, 0x9e781c114b50d82604334f0⟩,
  ⟨(36505, 19058, 5), 19, 0x9e781c1140501221a134150⟩,
  ⟨(36505, 31727, 0), 20, 0x69d4f495e3405a9698276a429⟩,
  ⟨(36595, 33764, 6), 20, 0x3b8ec809e0824890b4ed44124⟩,
  ⟨(36912, 2252, 10), 19, 0x29a33050e29e09684866a9b0⟩,
  ⟨(36950, 16126, 10), 20, 0x20aa199c03b42d410ca69144⟩,
  ⟨(37080, 10507, 7), 20, 0x41104595e36982b21da86c086⟩,
  ⟨(37080, 16119, 5), 20, 0x3acb1114e033564404c159101⟩,
  ⟨(37080, 16119, 10), 20, 0x20aa199c222824484c46a204⟩,
  ⟨(37080, 26229, 8), 20, 0x4417040de5825a9825ab68541⟩,
  ⟨(37297, 31689, 0), 20, 0x3c04f1b405818888214d484cd⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group28_checked : depthFiveAPCQIRepairWordsCase4Group28.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group29 : List CosetSolutionWord := [
  ⟨(37297, 31689, 4), 19, 0x1e0278da02c0c4440d04356d⟩,
  ⟨(37297, 31689, 7), 19, 0x1e0278da02c0c444164404cd⟩,
  ⟨(37297, 31689, 8), 19, 0x1e0278da02c16d410c44b56d⟩,
  ⟨(37297, 31689, 10), 20, 0x3c04f1b405818890ae07584cd⟩,
  ⟨(37337, 15982, 10), 20, 0x3acaf140056ac2482da86ae06⟩,
  ⟨(37396, 26327, 0), 20, 0x485a86ada13110d11e07789aa⟩,
  ⟨(37396, 26327, 7), 20, 0x3916d2bc256a0882355044110⟩,
  ⟨(37396, 26327, 8), 20, 0x3916d2bc256a088234ed49130⟩,
  ⟨(37396, 32229, 0), 20, 0x3ada589d4d040cd4c0e15850d⟩,
  ⟨(37410, 26733, 9), 19, 0x1c8b695e50a02a0ada140561⟩,
  ⟨(37410, 26733, 10), 19, 0x1c8b695e50ae092208709830⟩,
  ⟨(37563, 19004, 4), 20, 0x69d4f495e3820300a490311aa⟩,
  ⟨(37723, 4448, 3), 20, 0x69d4f495e30b6082242b234e9⟩,
  ⟨(37895, 2144, 3), 19, 0x1e060a04f0352d090f05c029⟩,
  ⟨(37895, 3487, 11), 20, 0x3c0c1409e03c02a09dab09828⟩,
  ⟨(37895, 14056, 2), 20, 0x4417040de50988d0b4e46a024⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group29_checked : depthFiveAPCQIRepairWordsCase4Group29.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group30 : List CosetSolutionWord := [
  ⟨(37895, 16413, 8), 18, 0x20d48606811502244f11e0d⟩,
  ⟨(38010, 19004, 5), 19, 0x1c2d386245308a381407110d⟩,
  ⟨(38073, 4063, 0), 19, 0x1e060a04f11c2d434860a888⟩,
  ⟨(38109, 24739, 11), 19, 0x9e781c110982d50608540e4⟩,
  ⟨(38858, 9071, 5), 20, 0x4402b681e021d6d21e0133429⟩,
  ⟨(39260, 6573, 11), 20, 0x44124309c2504f0440244c14d⟩,
  ⟨(39415, 6005, 11), 20, 0x4417040de30a48809e0169a0a⟩,
  ⟨(39668, 4765, 7), 19, 0x1d657814229a0b2202622486⟩,
  ⟨(39793, 9032, 1), 20, 0x5bcf1395e56a60b6a486504e1⟩,
  ⟨(39796, 1512, 8), 17, 0x882e081bca1311a1829a9⟩,
  ⟨(39860, 40129, 3), 19, 0x1c8b695e5691a181a0922dab⟩,
  ⟨(39949, 18917, 1), 19, 0x1e086984f11da721a0a2242d⟩,
  ⟨(39949, 18917, 10), 19, 0x1e086984f11da7225aa2182d⟩,
  ⟨(39949, 23959, 4), 19, 0x1e060a04f12db04410d5c0e4⟩,
  ⟨(39949, 23959, 6), 19, 0x1e060a04f118244b521340e4⟩,
  ⟨(39949, 23959, 11), 19, 0x1e060a04f11824405305b544⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group30_checked : depthFiveAPCQIRepairWordsCase4Group30.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Group31 : List CosetSolutionWord := [
  ⟨(40012, 16980, 11), 20, 0x3c0c1409e26a48b81a01829b0⟩,
  ⟨(40017, 11010, 5), 19, 0x2e0b098813b4882312270921⟩,
  ⟨(40017, 11010, 9), 19, 0x10550cce0408b0c14122da8⟩,
  ⟨(40080, 31713, 8), 20, 0x3acac0b9e5312070c12440609⟩,
  ⟨(40133, 24438, 6), 20, 0x3bd038ade3334c13b42982030⟩,
  ⟨(40133, 24438, 11), 20, 0x3acac0b9e50a0890b52158524⟩,
  ⟨(40201, 5835, 2), 19, 0x35415c1244416d381c25c089⟩,
  ⟨(40201, 7825, 5), 19, 0x1c8b695e50a6070ae044b427⟩,
  ⟨(40217, 10941, 7), 18, 0x1a6819a459e04815e50b50d⟩,
  ⟨(40217, 34090, 3), 20, 0x3bd038ade38060b09830090f0⟩,
  ⟨(40217, 34154, 3), 19, 0x402d501e24c0880982a0c12d⟩,
  ⟨(40308, 19418, 10), 19, 0x1e086984f110ed440e14348b⟩,
]

private theorem depthFiveAPCQIRepairWordsCase4Group31_checked : depthFiveAPCQIRepairWordsCase4Group31.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase4Part3 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase4Group24 ++
  depthFiveAPCQIRepairWordsCase4Group25 ++
  depthFiveAPCQIRepairWordsCase4Group26 ++
  depthFiveAPCQIRepairWordsCase4Group27 ++
  depthFiveAPCQIRepairWordsCase4Group28 ++
  depthFiveAPCQIRepairWordsCase4Group29 ++
  depthFiveAPCQIRepairWordsCase4Group30 ++
  depthFiveAPCQIRepairWordsCase4Group31

theorem depthFiveAPCQIRepairWordsCase4Part3_checked : depthFiveAPCQIRepairWordsCase4Part3.all (CosetSolutionWord.check ([7, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase4Part3,
    depthFiveAPCQIRepairWordsCase4Group24_checked,
    depthFiveAPCQIRepairWordsCase4Group25_checked,
    depthFiveAPCQIRepairWordsCase4Group26_checked,
    depthFiveAPCQIRepairWordsCase4Group27_checked,
    depthFiveAPCQIRepairWordsCase4Group28_checked,
    depthFiveAPCQIRepairWordsCase4Group29_checked,
    depthFiveAPCQIRepairWordsCase4Group30_checked,
    depthFiveAPCQIRepairWordsCase4Group31_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
