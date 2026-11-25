module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase0Group24 : List CosetSolutionWord := [
  ⟨(29385, 16175, 6), 20, 0x82e081bc25404900ac905c02b⟩,
  ⟨(29436, 32151, 3), 19, 0x1104809e2684ed5b4e14b48b⟩,
  ⟨(29447, 15633, 1), 20, 0x80530699a4491a78a04f0402b⟩,
  ⟨(29447, 24262, 4), 19, 0x22060a04f034d00ada43a5b0⟩,
  ⟨(30091, 19715, 7), 20, 0x309e781c110920b219a15b4e1⟩,
  ⟨(30091, 24474, 7), 20, 0x9e08495c30b4c4304e16c170⟩,
  ⟨(30091, 24474, 8), 20, 0x32c87801e224170584e16c170⟩,
  ⟨(30457, 6973, 5), 19, 0x1104809e0229a9221ab690c1⟩,
  ⟨(30481, 24158, 9), 19, 0x208b695e550504822060c164⟩,
  ⟨(30677, 31713, 6), 19, 0x4121589e034101812045b42b⟩,
  ⟨(31104, 22188, 0), 19, 0x1104809e25116181e0822028⟩,
  ⟨(31297, 2560, 5), 20, 0x43d038ade36994d0b60b0b564⟩,
  ⟨(31344, 24225, 9), 20, 0x4808e1182c825b00c1044b488⟩,
  ⟨(31344, 24230, 4), 19, 0x208b695e3305504c0898048a⟩,
  ⟨(31344, 24230, 10), 19, 0x208b695e3434e15c0898048a⟩,
  ⟨(31344, 39267, 10), 20, 0x43d038ade33c0c9805014b48a⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group24_checked : depthFiveAPCQIRepairWordsCase0Group24.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group25 : List CosetSolutionWord := [
  ⟨(31358, 20276, 11), 20, 0x2402d581e2240878202a82087⟩,
  ⟨(31497, 37656, 2), 18, 0x20b8206f186060982438607⟩,
  ⟨(31497, 37656, 3), 18, 0x20b8206f1860b821a442424⟩,
  ⟨(31497, 37656, 9), 17, 0x105c10378c303050481c24⟩,
  ⟨(31593, 38625, 1), 20, 0x19c6d0c14250602491e45bce5⟩,
  ⟨(31593, 38625, 10), 20, 0x82e081bc254049009a01585ab⟩,
  ⟨(31936, 1215, 0), 19, 0x1c26218813c0280c52378d24⟩,
  ⟨(32273, 20670, 1), 19, 0x1104595e50a5b0511105b570⟩,
  ⟨(32314, 26274, 4), 17, 0x105c103794276c110425a4⟩,
  ⟨(32555, 39739, 7), 20, 0x42da9809e24060469c896a024⟩,
  ⟨(32555, 39739, 8), 18, 0x88809e24060469c880a424⟩,
  ⟨(32555, 39739, 9), 18, 0x88809e24b43021e086a024⟩,
  ⟨(32583, 5229, 11), 19, 0x417040de542e0b0c10d40501⟩,
  ⟨(32583, 15956, 5), 17, 0xd38570341a44a06e1a60e⟩,
  ⟨(32822, 30704, 2), 20, 0x440c1409e0229ab235018288d⟩,
  ⟨(32822, 34310, 3), 20, 0x440c1409e23b6016a60669da1⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group25_checked : depthFiveAPCQIRepairWordsCase0Group25.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group26 : List CosetSolutionWord := [
  ⟨(32926, 28886, 3), 19, 0x4121589e05b55009a016856d⟩,
  ⟨(33245, 34497, 6), 18, 0x20b8206f285b04048d32887⟩,
  ⟨(33253, 34024, 0), 19, 0x402b681e0810cd385046c0c4⟩,
  ⟨(33253, 34024, 1), 19, 0x402b681e0811613c1246c0c4⟩,
  ⟨(33253, 34024, 2), 20, 0x4852d589c03b5303350d43488⟩,
  ⟨(33253, 34024, 4), 20, 0x3010550cce134d00a48a0c08b⟩,
  ⟨(33253, 34024, 11), 20, 0x4852d589c03b53058501405a9⟩,
  ⟨(33468, 38817, 5), 19, 0x417040de339204404f00b504⟩,
  ⟨(33774, 3550, 1), 18, 0x88809e2310e12410123524⟩,
  ⟨(34058, 28256, 3), 20, 0x334ea7a4af2b5703356d0c08a⟩,
  ⟨(34065, 2151, 2), 19, 0x402b681e08052d5408882e01⟩,
  ⟨(34113, 20287, 0), 20, 0x5960881a25441614120a0c144⟩,
  ⟨(34113, 21870, 1), 17, 0x10412046a82a309e401e04⟩,
  ⟨(34145, 11545, 11), 19, 0x1104595e5820282289040561⟩,
  ⟨(34145, 23921, 1), 20, 0x440513a9a5690c141161434d0⟩,
  ⟨(34145, 23921, 4), 20, 0x440513a9a5690c14c16d41170⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group26_checked : depthFiveAPCQIRepairWordsCase0Group26.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group27 : List CosetSolutionWord := [
  ⟨(34145, 23921, 9), 20, 0x440513a9a569170434c149170⟩,
  ⟨(34202, 34281, 0), 20, 0x5960881a2333424491b032c24⟩,
  ⟨(34202, 34281, 1), 20, 0x5960881a235b6045360609207⟩,
  ⟨(34202, 34281, 2), 20, 0x4852d589c0235445848d22c8a⟩,
  ⟨(34202, 34281, 5), 20, 0x5960881a2333424304ed090e1⟩,
  ⟨(34204, 5407, 4), 19, 0x1104809e23052d225a4485a7⟩,
  ⟨(34332, 28435, 11), 19, 0x417040de309c2d5348609150⟩,
  ⟨(34712, 27474, 5), 19, 0x417040de509db0305090b4e4⟩,
  ⟨(34712, 27474, 6), 19, 0x417040de509db0484ed21da7⟩,
  ⟨(34712, 38260, 5), 20, 0x440c1409e23048651101590ed⟩,
  ⟨(34712, 38260, 7), 20, 0x440c1409e06988b22e046a02a⟩,
  ⟨(34712, 38260, 8), 19, 0x1104595e35c0cd4b4280b609⟩,
  ⟨(34871, 16463, 10), 18, 0x161824305412458de5504e4⟩,
  ⟨(34905, 27748, 0), 19, 0x22086984f110ed3054d34026⟩,
  ⟨(34905, 27748, 7), 19, 0x22086984f110e46a20a2242b⟩,
  ⟨(35024, 8030, 3), 20, 0x4808e1182c385a90a42d0b4e1⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group27_checked : depthFiveAPCQIRepairWordsCase0Group27.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group28 : List CosetSolutionWord := [
  ⟨(35300, 32888, 9), 20, 0x4404f1a803534cd335300a608⟩,
  ⟨(35808, 32400, 5), 18, 0x88809e24056d22c8b22c90⟩,
  ⟨(36307, 492, 0), 17, 0x105c1037954d804e44048d⟩,
  ⟨(36479, 5506, 6), 18, 0x10f40e2b78ce169208091b0⟩,
  ⟨(36505, 18991, 9), 18, 0x88809e2405704b49022209⟩,
  ⟨(36505, 19058, 2), 20, 0x309e781c114b50d82604334f0⟩,
  ⟨(36505, 19058, 5), 19, 0x402b681e022c868248668530⟩,
  ⟨(36505, 31727, 0), 20, 0x9e08495c54b601312076a208⟩,
  ⟨(36595, 33764, 6), 19, 0x4124309c033521340245c121⟩,
  ⟨(36912, 2252, 10), 20, 0x5960881a255b4d0241304342d⟩,
  ⟨(36950, 16126, 10), 20, 0x511aa3b83161de55a07149a05⟩,
  ⟨(37080, 10507, 7), 19, 0x1104595e36982b21da86c086⟩,
  ⟨(37080, 16119, 5), 19, 0x417040de3691ab82c24829aa⟩,
  ⟨(37080, 16119, 10), 18, 0x165822068952131104385a4⟩,
  ⟨(37080, 26229, 8), 19, 0x417040de5825a9825ab68541⟩,
  ⟨(37297, 31689, 0), 20, 0x4404f1b405818888214d484cd⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group28_checked : depthFiveAPCQIRepairWordsCase0Group28.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group29 : List CosetSolutionWord := [
  ⟨(37297, 31689, 4), 19, 0x220278da02c0c4440d04356d⟩,
  ⟨(37297, 31689, 7), 19, 0x220278da02c0c444164404cd⟩,
  ⟨(37297, 31689, 8), 19, 0x220278da02c16d410c44b56d⟩,
  ⟨(37297, 31689, 10), 20, 0x4404f1b405818890ae07584cd⟩,
  ⟨(37337, 15982, 10), 20, 0x42caf140056ac2482da86ae06⟩,
  ⟨(37396, 26327, 0), 19, 0x348b684c44c104681c281c81⟩,
  ⟨(37396, 26327, 7), 20, 0x4116d2bc256a0882355044110⟩,
  ⟨(37396, 26327, 8), 20, 0x4116d2bc256a088234ed49130⟩,
  ⟨(37396, 32229, 0), 20, 0x42da589d4d040cd4c0e15850d⟩,
  ⟨(37410, 26733, 9), 19, 0x208b695e50a02a0ada140561⟩,
  ⟨(37410, 26733, 10), 19, 0x208b695e50ae092208709830⟩,
  ⟨(37563, 19004, 4), 20, 0x5960881a254b48d440875b544⟩,
  ⟨(37723, 4448, 3), 20, 0x5052d501c24056d4356d229b0⟩,
  ⟨(37895, 2144, 3), 19, 0x417040de5511443350123607⟩,
  ⟨(37895, 3487, 11), 19, 0x417040de309826819a144087⟩,
  ⟨(37895, 14056, 2), 19, 0x417040de50988d0b4e46a024⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group29_checked : depthFiveAPCQIRepairWordsCase0Group29.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group30 : List CosetSolutionWord := [
  ⟨(37895, 16413, 8), 18, 0x904402a229a46a04f11e0d⟩,
  ⟨(38010, 19004, 5), 20, 0x4410d309e0234c4412012194d⟩,
  ⟨(38073, 4063, 0), 19, 0x417040de50b6075b60144109⟩,
  ⟨(38109, 24739, 11), 20, 0x309e781c110982d50608540e4⟩,
  ⟨(38858, 9071, 5), 19, 0x402b681e021d6d21e0133429⟩,
  ⟨(39260, 6573, 11), 19, 0x4124309c2504f0440244c14d⟩,
  ⟨(39415, 6005, 11), 19, 0x417040de30a48809e0169a0a⟩,
  ⟨(39668, 4765, 7), 19, 0x21657814229a0b2202622486⟩,
  ⟨(39793, 9032, 1), 20, 0x2208b2bc23691013112482150⟩,
  ⟨(39796, 1512, 8), 16, 0x82e081bca1311a1829a9⟩,
  ⟨(39860, 40129, 3), 19, 0x208b695e5691a181a0922dab⟩,
  ⟨(39949, 18917, 1), 19, 0x417040de50996122c87690f0⟩,
  ⟨(39949, 18917, 10), 19, 0x417040de50996122c8a80550⟩,
  ⟨(39949, 23959, 4), 19, 0x1104595e3304c4491a868489⟩,
  ⟨(39949, 23959, 6), 19, 0x1104595e35c0cd4b42968489⟩,
  ⟨(39949, 23959, 11), 19, 0x1104595e33056d4b42968489⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group30_checked : depthFiveAPCQIRepairWordsCase0Group30.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Group31 : List CosetSolutionWord := [
  ⟨(40012, 16980, 11), 19, 0x1104809e25b541434300a08a⟩,
  ⟨(40017, 11010, 5), 19, 0x28860ae0d385a92312270921⟩,
  ⟨(40017, 11010, 9), 20, 0x8a0081184f4342a685ab829ab⟩,
  ⟨(40080, 31713, 8), 19, 0x402b681e2490cd82c904356d⟩,
  ⟨(40133, 24438, 6), 20, 0x43d038ade3334c13b42982030⟩,
  ⟨(40133, 24438, 11), 19, 0x402b681e022c90585b04b521⟩,
  ⟨(40201, 5835, 2), 19, 0x417040de369829805a682da6⟩,
  ⟨(40201, 7825, 5), 19, 0x208b695e50a6070ae044b427⟩,
  ⟨(40217, 10941, 7), 19, 0x19a6819a459e04815e50b50d⟩,
  ⟨(40217, 34090, 3), 20, 0x43d038ade38060b09830090f0⟩,
  ⟨(40217, 34154, 3), 20, 0x3402d501e24c0880982a0c12d⟩,
  ⟨(40308, 19418, 10), 19, 0x22086984f110ed440e14348b⟩,
]

private theorem depthFiveAPCQIRepairWordsCase0Group31_checked : depthFiveAPCQIRepairWordsCase0Group31.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase0Part3 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase0Group24 ++
  depthFiveAPCQIRepairWordsCase0Group25 ++
  depthFiveAPCQIRepairWordsCase0Group26 ++
  depthFiveAPCQIRepairWordsCase0Group27 ++
  depthFiveAPCQIRepairWordsCase0Group28 ++
  depthFiveAPCQIRepairWordsCase0Group29 ++
  depthFiveAPCQIRepairWordsCase0Group30 ++
  depthFiveAPCQIRepairWordsCase0Group31

theorem depthFiveAPCQIRepairWordsCase0Part3_checked : depthFiveAPCQIRepairWordsCase0Part3.all (CosetSolutionWord.check ([6, 16, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase0Part3,
    depthFiveAPCQIRepairWordsCase0Group24_checked,
    depthFiveAPCQIRepairWordsCase0Group25_checked,
    depthFiveAPCQIRepairWordsCase0Group26_checked,
    depthFiveAPCQIRepairWordsCase0Group27_checked,
    depthFiveAPCQIRepairWordsCase0Group28_checked,
    depthFiveAPCQIRepairWordsCase0Group29_checked,
    depthFiveAPCQIRepairWordsCase0Group30_checked,
    depthFiveAPCQIRepairWordsCase0Group31_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
