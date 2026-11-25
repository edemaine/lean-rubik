module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for positions in the A coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixPointWords88 : List CosetSolutionWord := [
  ⟨(16080, 28793, 5), 17, 0x1050ccd4282b2b4d033486⟩,
  ⟨(16080, 28793, 8), 17, 0x25860b834886bccf0b12c⟩,
  ⟨(16080, 28793, 9), 17, 0x6140c149e0668d20534a2⟩,
  ⟨(16080, 28793, 10), 17, 0xb6ae01504e38a9e66118a⟩,
  ⟨(16080, 28793, 11), 17, 0x231206834296bd6f2310c⟩,
  ⟨(16460, 28652, 2), 17, 0xb141054c046011a6090d0⟩,
  ⟨(16460, 28652, 3), 17, 0x628510224f04892383487⟩,
  ⟨(16460, 28652, 6), 17, 0x448da15160b0a6080c048⟩,
  ⟨(16460, 28652, 7), 17, 0x6141004c04b036046c0cb⟩,
  ⟨(16460, 28652, 8), 17, 0x31206834296bd6f2310c⟩,
  ⟨(16460, 28652, 9), 17, 0x4448e5b0eb692044c16e⟩,
  ⟨(16460, 28652, 10), 17, 0x440ce43c00b1a5a881161⟩,
  ⟨(16460, 28652, 11), 17, 0x5860b834886bccf0b12c⟩,
  ⟨(16687, 1457, 2), 17, 0x5805e5141a72b8071c40a⟩,
  ⟨(16687, 1457, 6), 17, 0x5b4e0594e18220a1a046⟩,
  ⟨(16687, 1457, 7), 17, 0x75b5700a068685a3504a6⟩
]

private theorem aPrefixPointWords88_checked : aPrefixPointWords88.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords89 : List CosetSolutionWord := [
  ⟨(16687, 10101, 0), 17, 0x80b4ed5888668a0239609⟩,
  ⟨(16687, 10101, 7), 17, 0x24352d591cb79e2972428⟩,
  ⟨(16687, 10101, 11), 17, 0x3920620601899e1625c7⟩,
  ⟨(16687, 21270, 1), 17, 0x2240e558e0548da433544⟩,
  ⟨(16687, 21270, 7), 17, 0x21d901308e03206240f0⟩,
  ⟨(16687, 21270, 10), 17, 0x553448028461ada13b604⟩,
  ⟨(16687, 26215, 0), 17, 0x489dc8605e96858454142⟩,
  ⟨(16687, 26215, 4), 17, 0x2618286198a24427899a4⟩,
  ⟨(16687, 26215, 8), 17, 0x6198902982914027819a4⟩,
  ⟨(16687, 26215, 11), 17, 0x962da05182d0bd500bd30⟩,
  ⟨(16696, 1460, 1), 17, 0x380623041aa1b04a2bc47⟩,
  ⟨(16696, 1460, 9), 17, 0x24354240d4182e072ac09⟩,
  ⟨(16696, 1460, 10), 17, 0xa435100acab685a538469⟩,
  ⟨(16696, 10096, 0), 17, 0xb0b54d400896820050e06⟩,
  ⟨(16696, 10096, 8), 17, 0x23920620601899e1625c7⟩,
  ⟨(16696, 10096, 10), 17, 0x5b4cd411888a9e66182b⟩
]

private theorem aPrefixPointWords89_checked : aPrefixPointWords89.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords90 : List CosetSolutionWord := [
  ⟨(16696, 21271, 2), 17, 0x2414341603315a44b4e4⟩,
  ⟨(16696, 21271, 7), 17, 0x33b40b11c092a1a153604⟩,
  ⟨(16696, 21271, 10), 17, 0x2229d00388c13a0924150⟩,
  ⟨(16696, 26214, 0), 17, 0x47a98b70626685c43c0e0⟩,
  ⟨(16696, 26214, 5), 17, 0x7242b725c723c2a7a5a4⟩,
  ⟨(16696, 26214, 8), 17, 0x6721a23a42d0b8ed0b8d0⟩,
  ⟨(16696, 26214, 11), 17, 0x92a4901a4260402a825a4⟩,
  ⟨(17352, 3820, 0), 17, 0x148d443c0a6111104c110⟩,
  ⟨(17352, 3820, 11), 17, 0x3500e2689a62a80d02028⟩,
  ⟨(17352, 14270, 10), 16, 0x34122589a349570334cb⟩,
  ⟨(17352, 22699, 0), 17, 0x231300a9887a98a0bccc⟩,
  ⟨(17352, 22699, 1), 17, 0x919c2d33545309a12348a⟩,
  ⟨(17352, 22699, 2), 17, 0x101ada1334a622c8d48165⟩,
  ⟨(17352, 22699, 4), 17, 0x4484cd5188d2a00a04028⟩,
  ⟨(17352, 22699, 6), 17, 0x5362862dc77409143971⟩,
  ⟨(17352, 22699, 7), 17, 0xd384d06ac4a2404f611ee⟩
]

private theorem aPrefixPointWords90_checked : aPrefixPointWords90.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords91 : List CosetSolutionWord := [
  ⟨(17352, 22699, 9), 17, 0x919e0980545309a12348a⟩,
  ⟨(17352, 22699, 10), 17, 0x81a8305c0e5589a12348a⟩,
  ⟨(17352, 22699, 11), 16, 0x2186d501434014d2240d⟩,
  ⟨(17352, 36566, 3), 17, 0x6982b69a0a02c672a40d⟩,
  ⟨(17352, 36566, 9), 17, 0x6034f0519a150d236aa07⟩,
  ⟨(17540, 9524, 1), 17, 0x448d44534061a209690c1⟩,
  ⟨(17540, 9524, 2), 17, 0xb1352043446036046c0cb⟩,
  ⟨(17540, 9524, 3), 17, 0xb2852d2214d409036c08a⟩,
  ⟨(17540, 9524, 4), 17, 0x4302f5c4eb805a14b56f⟩,
  ⟨(17540, 9524, 5), 17, 0x440e01395a60a1a90b449⟩,
  ⟨(17540, 9524, 7), 17, 0x6135254344b0120b0916d⟩,
  ⟨(17540, 9524, 8), 17, 0x591ab83428838ce24531⟩,
  ⟨(17540, 9524, 11), 17, 0x305a6834898396e0c511⟩,
  ⟨(17570, 4515, 1), 17, 0x44820721c4b11a0b22490⟩,
  ⟨(17570, 4515, 3), 17, 0x53a8a9034662a42469828⟩,
  ⟨(17570, 4515, 6), 17, 0x440144534461188682430⟩
]

private theorem aPrefixPointWords91_checked : aPrefixPointWords91.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords92 : List CosetSolutionWord := [
  ⟨(17570, 4515, 7), 17, 0x4480e43c04b11a0b22490⟩,
  ⟨(17570, 4515, 8), 17, 0x4401aa228461188682430⟩,
  ⟨(17570, 4515, 9), 17, 0x44820721c4b11a0682090⟩,
  ⟨(17570, 4515, 10), 17, 0x691648220d1186a2a048⟩,
  ⟨(17570, 4515, 11), 17, 0x4480e43c04b11a0682090⟩,
  ⟨(17570, 8748, 2), 17, 0x430a0a228080260821890⟩,
  ⟨(17570, 8748, 3), 17, 0x33a866134a9198246a42b⟩,
  ⟨(17570, 8748, 6), 17, 0x430a0a228080208921890⟩,
  ⟨(17570, 8748, 7), 17, 0x26910482db0024a71ac0b⟩,
  ⟨(17570, 8748, 8), 17, 0x430944540080208921890⟩,
  ⟨(17570, 8748, 9), 17, 0x4588e43b4090248981830⟩,
  ⟨(17570, 8748, 10), 17, 0x430944540080260821890⟩,
  ⟨(17570, 8748, 11), 17, 0x4589a721c090248981830⟩,
  ⟨(17570, 26194, 10), 17, 0xe2ac2d0a46c135046ae06⟩,
  ⟨(17570, 26951, 7), 17, 0xc1a02d098ae035646a209⟩,
  ⟨(17594, 2726, 2), 17, 0x70b530535253b4ac4c16e⟩
]

private theorem aPrefixPointWords92_checked : aPrefixPointWords92.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords93 : List CosetSolutionWord := [
  ⟨(17594, 7699, 1), 17, 0x3310e35050312da7690d0⟩,
  ⟨(17594, 7699, 6), 17, 0x160a007154502e080a48d⟩,
  ⟨(17596, 22729, 1), 17, 0x968cc34c0a62c02609e06⟩,
  ⟨(17596, 22729, 7), 17, 0x53202611c064130229a1⟩,
  ⟨(17596, 22729, 10), 17, 0x8286044354480da812caa⟩,
  ⟨(17596, 25440, 3), 17, 0x90984482c6a6854368164⟩,
  ⟨(17596, 25440, 4), 17, 0x70b40d3ac102285050161⟩,
  ⟨(17596, 25440, 6), 17, 0x281de8891cb60609684cb⟩,
  ⟨(17596, 25440, 7), 17, 0x281a20792227ac30404ed⟩,
  ⟨(17596, 25440, 8), 17, 0x28280614008005a1310ed⟩,
  ⟨(17596, 25440, 9), 17, 0x281c490404b0342b6a88a⟩,
  ⟨(17596, 25440, 10), 17, 0x281ca61b4a81c08b8196d⟩,
  ⟨(17596, 25440, 11), 17, 0xd2a1a258a0902c266a204⟩,
  ⟨(17596, 26214, 0), 17, 0xf229a40b4c433964485c0⟩,
  ⟨(17596, 26214, 2), 17, 0x3534111b4af1c08868541⟩,
  ⟨(17596, 39174, 0), 17, 0x86982a0a08d1b4e082487⟩
]

private theorem aPrefixPointWords93_checked : aPrefixPointWords93.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords94 : List CosetSolutionWord := [
  ⟨(17604, 4413, 2), 17, 0x5534692a84b1b60869c90⟩,
  ⟨(17604, 13796, 2), 17, 0x780526804c358da92ac70⟩,
  ⟨(17604, 13796, 5), 17, 0xd0a607205253406b2a0a8⟩,
  ⟨(17604, 13796, 8), 17, 0x7588e4400cd5c08a0a8a8⟩,
  ⟨(17610, 35451, 1), 17, 0x341140384c5025aa8110d⟩,
  ⟨(17610, 35451, 8), 17, 0x341140384c50202a2352d⟩,
  ⟨(17610, 39658, 9), 17, 0xd126072ac67034103b606⟩,
  ⟨(17615, 29440, 2), 17, 0x15c105520aa1c0e269124⟩,
  ⟨(17615, 29440, 6), 17, 0xd198478010d80504804a8⟩,
  ⟨(17615, 29440, 11), 17, 0xc040aa80a045308a2a4c4⟩,
  ⟨(17615, 33472, 2), 17, 0xe13562888912320453d24⟩,
  ⟨(17954, 20760, 3), 17, 0x43481505ab1c46d2bc69⟩,
  ⟨(17954, 20760, 11), 17, 0x4b481386092b8b01b0a8⟩,
  ⟨(18460, 24913, 4), 17, 0x221a0143487619c162188⟩,
  ⟨(18460, 24913, 10), 17, 0x249229629eb62c888054d⟩,
  ⟨(18465, 20536, 2), 17, 0x6185a4341446960602467⟩
]

private theorem aPrefixPointWords94_checked : aPrefixPointWords94.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords95 : List CosetSolutionWord := [
  ⟨(18465, 20536, 5), 17, 0x443510510281b48a2ac6b⟩,
  ⟨(18465, 28365, 2), 17, 0x6a1c2611c062201590ed⟩,
  ⟨(18465, 28365, 3), 16, 0x34100241023846a68921⟩,
  ⟨(18465, 28365, 4), 17, 0x6a8ab1c0a91b4866a12d⟩,
  ⟨(18465, 28365, 5), 17, 0x6a848034460402681c8a⟩,
  ⟨(18465, 28365, 10), 17, 0x6a848034460402682827⟩,
  ⟨(18465, 28365, 11), 17, 0x4785245bcc43283009185⟩,
  ⟨(18465, 34864, 0), 17, 0x68202a098902c0e26ac8a⟩,
  ⟨(18468, 5160, 0), 17, 0x5c04619c081a20b0b4e4⟩,
  ⟨(18468, 10814, 3), 17, 0x11380ae395a021c8c23ce4⟩,
  ⟨(18468, 15250, 2), 17, 0x11034a7689a43c4872c147⟩,
  ⟨(18468, 15250, 4), 17, 0xf0bce2244513c14551604⟩,
  ⟨(18468, 15250, 7), 17, 0x11034a7689a43c4872a8ed⟩,
  ⟨(18468, 15250, 9), 17, 0xa806028180a2406a2a9ab⟩,
  ⟨(18468, 15250, 10), 16, 0x804e569945505a281c69⟩,
  ⟨(18468, 31289, 0), 17, 0x70a8e038602809244b504⟩
]

private theorem aPrefixPointWords95_checked : aPrefixPointWords95.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart11 : List CosetSolutionWord :=
  aPrefixPointWords88 ++
  aPrefixPointWords89 ++
  aPrefixPointWords90 ++
  aPrefixPointWords91 ++
  aPrefixPointWords92 ++
  aPrefixPointWords93 ++
  aPrefixPointWords94 ++
  aPrefixPointWords95

theorem aPrefixPointWordsPart11_checked : aPrefixPointWordsPart11.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart11,
    aPrefixPointWords88_checked,
    aPrefixPointWords89_checked,
    aPrefixPointWords90_checked,
    aPrefixPointWords91_checked,
    aPrefixPointWords92_checked,
    aPrefixPointWords93_checked,
    aPrefixPointWords94_checked,
    aPrefixPointWords95_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
