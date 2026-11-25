module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for repair positions in the AN coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def anPrefixRepairWords40 : List CosetSolutionWord := [
  ⟨(26226, 13367, 3), 18, 0x558543819a43b486685a1⟩,
  ⟨(26226, 13367, 4), 18, 0x5485436a0870b530385aa⟩,
  ⟨(26226, 13367, 5), 18, 0x5485456a4270c12d24141⟩,
  ⟨(26226, 13367, 7), 18, 0x5485456a428811a60b521⟩,
  ⟨(26226, 13367, 8), 18, 0x5585456a5ab811a823501⟩,
  ⟨(26226, 13367, 11), 18, 0x5485456a207811100b4e1⟩,
  ⟨(26226, 18154, 0), 18, 0x5590e3311446a42622a06⟩,
  ⟨(26226, 18154, 1), 18, 0x5590e3310e1821a68282b⟩,
  ⟨(26226, 18154, 3), 18, 0x5590e35b4f0225a68282b⟩,
  ⟨(26226, 18154, 4), 18, 0x5590e3311446a4286a828⟩,
  ⟨(26226, 18154, 5), 18, 0x5590e35b4f0225a821e09⟩,
  ⟨(26226, 18154, 8), 18, 0x5590e3310e18248609e06⟩,
  ⟨(26226, 18154, 10), 18, 0x5590e35b4f0220286a828⟩,
  ⟨(26226, 18154, 11), 18, 0x5590e35b54d0a60669c2b⟩,
  ⟨(26226, 34452, 1), 18, 0x54360b80144540ad21da1⟩,
  ⟨(26226, 34452, 3), 18, 0x5585456a5a454029811a1⟩,
]

private theorem anPrefixRepairWords40_checked :
    anPrefixRepairWords40.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords41 : List CosetSolutionWord := [
  ⟨(26226, 34452, 8), 18, 0x5590e36a1aa8110d23544⟩,
  ⟨(26226, 34452, 10), 18, 0x18080980311a45120b091a9⟩,
  ⟨(26226, 35835, 2), 18, 0x435b608808e43c06d229a1⟩,
  ⟨(26226, 35835, 3), 18, 0x43404e3699a43c026811a1⟩,
  ⟨(26226, 35835, 7), 18, 0x1c2801c069144411104342a⟩,
  ⟨(26226, 35835, 11), 18, 0x4331145699aa8056d0b4e1⟩,
  ⟨(26520, 7267, 3), 18, 0x558543819a43c029685a4⟩,
  ⟨(26520, 7267, 7), 17, 0x72182458a0721c2382a0a⟩,
  ⟨(26520, 18147, 0), 18, 0x43311436ae0a6850d0c0e4⟩,
  ⟨(26570, 4731, 0), 18, 0x54854540606221ab0a5a8⟩,
  ⟨(26570, 4731, 1), 18, 0x5485454b4268260682429⟩,
  ⟨(26570, 4731, 6), 18, 0x548545406062248b6a1a8⟩,
  ⟨(26570, 4731, 7), 18, 0x5485454060b6a5ab0a5a8⟩,
  ⟨(26570, 9730, 2), 18, 0x548545334c44c0cd22c29⟩,
  ⟨(26570, 9730, 5), 18, 0x548545334c4410c169829⟩,
  ⟨(26570, 9730, 6), 18, 0x1c5885e3700e15911048541⟩,
]

private theorem anPrefixRepairWords41_checked :
    anPrefixRepairWords41.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords42 : List CosetSolutionWord := [
  ⟨(26572, 32300, 1), 17, 0xa29c302a9a53103022428⟩,
  ⟨(26572, 32300, 4), 18, 0x67686055090d805a922204⟩,
  ⟨(26572, 32300, 11), 18, 0x70b40701c8b811615b601⟩,
  ⟨(26572, 35781, 1), 18, 0x2a02887801615412d4b4c4⟩,
  ⟨(26572, 35781, 3), 18, 0x2a2a88a80164535045b524⟩,
  ⟨(26572, 35781, 6), 18, 0x2a02887801043b56449164⟩,
  ⟨(26572, 35781, 8), 18, 0x2a02887800cd5050d4b4c4⟩,
  ⟨(26577, 29440, 0), 18, 0x872350438964534c1585a6⟩,
  ⟨(26577, 29440, 1), 18, 0x8723504388d051161585a6⟩,
  ⟨(26577, 29440, 3), 18, 0x8723504388d0511613348b⟩,
  ⟨(26577, 29440, 4), 18, 0x8723504389013c110305a6⟩,
  ⟨(26577, 29440, 8), 18, 0x8723504388d0384d0305a6⟩,
  ⟨(26577, 33472, 0), 17, 0x2505a36950d3860881104⟩,
  ⟨(26577, 33472, 4), 17, 0x2505a369570226043b4c4⟩,
  ⟨(26580, 7369, 0), 18, 0x5590e34353031208690e1⟩,
  ⟨(26580, 7369, 3), 18, 0x5590e34350433489690e1⟩,
]

private theorem anPrefixRepairWords42_checked :
    anPrefixRepairWords42.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords43 : List CosetSolutionWord := [
  ⟨(26580, 7369, 4), 18, 0xc580d0d01e046ada142828⟩,
  ⟨(26580, 7369, 5), 18, 0x5590e3491105b489690e1⟩,
  ⟨(26580, 7369, 6), 18, 0x548543590cd4b426804e1⟩,
  ⟨(26580, 7369, 7), 18, 0x5590e3491213402980541⟩,
  ⟨(26580, 7369, 8), 18, 0x5590e34912159208690e1⟩,
  ⟨(26580, 18390, 1), 18, 0x54854340490441700ac8a⟩,
  ⟨(26580, 18390, 5), 18, 0x5485434b601404cd22c27⟩,
  ⟨(26580, 18390, 11), 18, 0x70b4ad1a430310c16c02d⟩,
  ⟨(26580, 23718, 2), 18, 0x5585b03812d0ada80988a⟩,
  ⟨(26580, 23718, 6), 18, 0x5490e34348b0a02b229b0⟩,
  ⟨(26580, 23718, 7), 18, 0x43304e3691705912141141⟩,
  ⟨(26586, 20366, 0), 17, 0x91b40668e0721889219a1⟩,
  ⟨(26586, 20366, 5), 18, 0x123680cd1c0e44282882da1⟩,
  ⟨(26586, 20366, 6), 18, 0x123680cd1c0e43110d3a5a1⟩,
  ⟨(26586, 20366, 8), 17, 0x91b40668e0a0ae0982da1⟩,
  ⟨(26586, 20366, 10), 17, 0x91b40668e0a0982882da1⟩,
]

private theorem anPrefixRepairWords43_checked :
    anPrefixRepairWords43.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords44 : List CosetSolutionWord := [
  ⟨(26586, 20366, 11), 18, 0x123680cd19c8a6a02882da1⟩,
  ⟨(26586, 22411, 4), 18, 0x4d1416238e035b42824027⟩,
  ⟨(26586, 22411, 6), 18, 0x20a38da2391a23102b21e03⟩,
  ⟨(26610, 2256, 4), 18, 0xc0501a43a5a55c0276ac29⟩,
  ⟨(26610, 2256, 5), 18, 0x140485a80a406804868048b⟩,
  ⟨(26610, 2256, 6), 18, 0x140485a80a40b2360623606⟩,
  ⟨(26610, 2256, 7), 18, 0xc580d0d0354440609684c4⟩,
  ⟨(26610, 2256, 10), 18, 0x340da540d04820246a424⟩,
  ⟨(27240, 30841, 0), 18, 0x76920368d216a5a6505a1⟩,
  ⟨(27452, 30486, 0), 18, 0x1238156d110e180609221a8⟩,
  ⟨(27690, 30600, 1), 18, 0x186134a9615614060881c24⟩,
  ⟨(27690, 30600, 2), 18, 0x258096081600305a7219a4⟩,
  ⟨(27690, 30600, 5), 18, 0x1425b561428496988a2220a⟩,
  ⟨(27690, 30600, 6), 18, 0x10a29c48689416adab804c1⟩,
  ⟨(27690, 30600, 9), 18, 0x87041212180a014e23b407⟩,
  ⟨(27980, 3630, 2), 18, 0x1501a424409a1381a4508f0⟩,
]

private theorem anPrefixRepairWords44_checked :
    anPrefixRepairWords44.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords45 : List CosetSolutionWord := [
  ⟨(27980, 3630, 7), 18, 0x340da5416086a20b6a609⟩,
  ⟨(28034, 20948, 3), 18, 0x1c2801c021a0142828829a1⟩,
  ⟨(28036, 37969, 5), 18, 0x1238156d120285342d22db0⟩,
  ⟨(28041, 4408, 8), 18, 0xa21e02381a4305ab09890⟩,
  ⟨(28044, 24913, 6), 18, 0x7240b01a1a96856122c8b⟩,
  ⟨(28055, 35776, 8), 18, 0x4a24070299412348a821a6⟩,
  ⟨(29428, 738, 1), 18, 0x5590e54402b2417030550⟩,
  ⟨(29428, 738, 7), 18, 0x548545691104c16134150⟩,
  ⟨(29428, 34552, 4), 18, 0x43304e54c10d3342824150⟩,
  ⟨(29428, 34552, 8), 17, 0x2505a3694e968504405b0⟩,
  ⟨(29428, 34552, 10), 18, 0x43304e54c10d5860924150⟩,
  ⟨(29428, 34552, 11), 18, 0xd0a8b02c10d0ac8b0b490⟩,
  ⟨(29428, 36596, 0), 18, 0xd0a80a110cd0a02653604⟩,
  ⟨(29428, 36596, 8), 18, 0x43304e5584905c1216a20a⟩,
  ⟨(29428, 37220, 8), 18, 0x7240b02c12469db03412d⟩,
  ⟨(29433, 16687, 3), 18, 0x4331143684d05850d440f0⟩,
]

private theorem anPrefixRepairWords45_checked :
    anPrefixRepairWords45.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords46 : List CosetSolutionWord := [
  ⟨(29568, 9739, 0), 18, 0x180809825410d41101585a8⟩,
  ⟨(29568, 9739, 2), 18, 0x180809823b52149101585a8⟩,
  ⟨(29568, 9739, 10), 18, 0x180809823b5104b5105c029⟩,
  ⟨(29588, 21203, 4), 18, 0x1238156d02c886ac24491a8⟩,
  ⟨(29588, 31826, 0), 18, 0xd0a80a119a722c8d505a9⟩,
  ⟨(29834, 9928, 5), 18, 0x43304e3824296c1016ada4⟩,
  ⟨(29834, 9928, 6), 18, 0x43304e569890386060c030⟩,
  ⟨(29834, 19936, 0), 18, 0x5485450b52d404880c0d0⟩,
  ⟨(29834, 19936, 1), 18, 0x5585436a5a4534880b490⟩,
  ⟨(29834, 19936, 3), 18, 0x5485450b5014848968570⟩,
  ⟨(29834, 19936, 10), 18, 0x5590e581a0a690c4810ed⟩,
  ⟨(29834, 31077, 0), 18, 0x43304e30b4cd5848b0c130⟩,
  ⟨(29834, 31077, 2), 18, 0x43304e56ada45342b23490⟩,
  ⟨(29834, 31077, 3), 18, 0x43304e30b5613048668510⟩,
  ⟨(29834, 31077, 7), 18, 0x43304e30b5613048b0c130⟩,
  ⟨(29834, 34077, 4), 18, 0x5590e582c26811a96856d⟩,
]

private theorem anPrefixRepairWords46_checked :
    anPrefixRepairWords46.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords47 : List CosetSolutionWord := [
  ⟨(29834, 34077, 9), 18, 0x55854582c8a0b561690f0⟩,
  ⟨(29850, 14993, 1), 18, 0x43411456adaa68561804f0⟩,
  ⟨(29850, 14993, 10), 18, 0x43304e5699a769161684ed⟩,
  ⟨(29850, 32276, 2), 18, 0x5590e36a1a76850180550⟩,
  ⟨(29850, 32276, 7), 18, 0x5485436a5aa691016854d⟩,
  ⟨(30120, 14669, 0), 18, 0x340e004892d3408650550⟩,
  ⟨(30120, 17912, 6), 18, 0x1c2801c0229a8224300c12d⟩,
  ⟨(30140, 33900, 0), 18, 0xc182606834e2685006988b⟩,
  ⟨(30140, 33900, 2), 18, 0x14d12db032a00385a3804e5⟩,
  ⟨(30140, 33900, 10), 18, 0x54960150940825a13a427⟩,
  ⟨(30498, 12794, 3), 18, 0x1223816d13427225a9821a1⟩,
  ⟨(30498, 12794, 4), 18, 0xd82a0b0910069602395a2⟩,
  ⟨(30498, 12794, 5), 18, 0x1238156d01a082182444089⟩,
  ⟨(30503, 24217, 11), 18, 0x1c2801c24b4eb6a42d405a8⟩,
  ⟨(30503, 29833, 6), 17, 0x91c0ab6890159204699a4⟩,
  ⟨(30503, 29833, 8), 18, 0x1c2801c0406090c12d48521⟩,
]

private theorem anPrefixRepairWords47_checked :
    anPrefixRepairWords47.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWordsPart5 : List CosetSolutionWord :=
  anPrefixRepairWords40 ++
  anPrefixRepairWords41 ++
  anPrefixRepairWords42 ++
  anPrefixRepairWords43 ++
  anPrefixRepairWords44 ++
  anPrefixRepairWords45 ++
  anPrefixRepairWords46 ++
  anPrefixRepairWords47

theorem anPrefixRepairWordsPart5_checked : anPrefixRepairWordsPart5.all (CosetSolutionWord.check [13, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, anPrefixRepairWordsPart5,
    anPrefixRepairWords40_checked,
    anPrefixRepairWords41_checked,
    anPrefixRepairWords42_checked,
    anPrefixRepairWords43_checked,
    anPrefixRepairWords44_checked,
    anPrefixRepairWords45_checked,
    anPrefixRepairWords46_checked,
    anPrefixRepairWords47_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
