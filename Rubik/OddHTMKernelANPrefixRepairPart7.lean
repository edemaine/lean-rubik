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

def anPrefixRepairWords56 : List CosetSolutionWord := [
  ⟨(36479, 849, 4), 18, 0x1c2801c0334cd5920444161⟩,
  ⟨(36479, 849, 7), 18, 0x1c2801c0584c15b48d4c161⟩,
  ⟨(36479, 849, 11), 17, 0x690e568d2d099a154130⟩,
  ⟨(36479, 6503, 0), 18, 0x123680cd284c43b48b69a04⟩,
  ⟨(37094, 28161, 1), 18, 0x10038cd02a2045410d585aa⟩,
  ⟨(37094, 28161, 10), 18, 0x10038cd02a4305053059207⟩,
  ⟨(37099, 4607, 5), 18, 0x186134a9615614c08b234e1⟩,
  ⟨(37099, 4607, 9), 18, 0x186134a9614cd4408b234e1⟩,
  ⟨(37099, 4607, 11), 18, 0x186134a961561411a6234e1⟩,
  ⟨(37127, 3645, 1), 18, 0x2b3402a691606984b68120⟩,
  ⟨(37127, 3645, 3), 18, 0x1808098221da682c300c161⟩,
  ⟨(37140, 20587, 9), 18, 0x5485436a48a2356d3920a⟩,
  ⟨(37140, 32371, 10), 18, 0x5490e381a086860681121⟩,
  ⟨(37208, 12532, 7), 17, 0x802846681103402880550⟩,
  ⟨(37208, 12532, 11), 18, 0x55854581a0a6916d240e1⟩,
  ⟨(37208, 12551, 2), 18, 0x1c2801c23120122607091a6⟩,
]

private theorem anPrefixRepairWords56_checked :
    anPrefixRepairWords56.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords57 : List CosetSolutionWord := [
  ⟨(37208, 12551, 9), 18, 0x5485450b50148489684c1⟩,
  ⟨(37208, 17458, 1), 18, 0x180809804920121a0a091a9⟩,
  ⟨(37208, 17458, 6), 18, 0x43304e30b4cd3360623501⟩,
  ⟨(37208, 17467, 8), 18, 0x43311438220781110234e4⟩,
  ⟨(37208, 17467, 10), 17, 0xb11c09689704c02b804f0⟩,
  ⟨(37327, 2253, 2), 18, 0x180809823b52149101585a9⟩,
  ⟨(37884, 722, 2), 18, 0x558543684ca22606225a7⟩,
  ⟨(37884, 722, 10), 18, 0x55854368501328866a20a⟩,
  ⟨(37884, 8872, 1), 18, 0x5590e5411a66a20924150⟩,
  ⟨(37884, 8872, 8), 18, 0x43411450a604510cd434cd⟩,
  ⟨(37884, 8872, 9), 18, 0x5590e5411ab0a60924150⟩,
  ⟨(37884, 8872, 11), 18, 0x7240b02c0244060b6ae04⟩,
  ⟨(37884, 14492, 8), 18, 0x1c2801c02417042a0141144⟩,
  ⟨(37884, 20132, 0), 18, 0x1c2801c0811643120b69e04⟩,
  ⟨(37884, 20132, 8), 18, 0x1c2801c2699ab6850121c2a⟩,
  ⟨(37895, 5887, 3), 18, 0x5490e33114d5c0880c10d⟩,
]

private theorem anPrefixRepairWords57_checked :
    anPrefixRepairWords57.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords58 : List CosetSolutionWord := [
  ⟨(38340, 25415, 2), 17, 0x721cad410e2340e440510⟩,
  ⟨(38340, 25415, 5), 18, 0xe4395a821c474854d44130⟩,
  ⟨(38351, 2868, 6), 18, 0x25596090980d585a722c2d⟩,
  ⟨(38351, 2868, 10), 18, 0x1502a024301a4828ad39140⟩,
  ⟨(38666, 2541, 5), 18, 0x43411456adaa684c1684ed⟩,
  ⟨(38666, 2541, 6), 18, 0x4331145699aa804c469150⟩,
  ⟨(38666, 2541, 8), 18, 0x1c2801c0690e14b530491a7⟩,
  ⟨(38666, 2541, 11), 18, 0x1c2801c06914441121411a7⟩,
  ⟨(38666, 4817, 0), 18, 0x5485456a428811a60b510⟩,
  ⟨(38666, 4817, 1), 18, 0x5585456a5a60c0890c130⟩,
  ⟨(38666, 4817, 2), 18, 0x5590e56a08a24101690ed⟩,
  ⟨(38666, 4817, 3), 18, 0x5485456a2082342680530⟩,
  ⟨(38666, 4817, 4), 18, 0x55854382c2d385a60c030⟩,
  ⟨(38666, 4817, 5), 18, 0x5590e56a60a805248054d⟩,
  ⟨(38666, 4817, 6), 18, 0x54854382da45342b0c090⟩,
  ⟨(38666, 4817, 7), 18, 0x54854381890386060c090⟩,
]

private theorem anPrefixRepairWords58_checked :
    anPrefixRepairWords58.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords59 : List CosetSolutionWord := [
  ⟨(38666, 4817, 8), 18, 0x5485436a607691215402a⟩,
  ⟨(38666, 4817, 9), 18, 0x5585456a02b2342868510⟩,
  ⟨(38666, 4817, 10), 18, 0x5590e3819a1534862348d⟩,
  ⟨(38666, 4817, 11), 18, 0x5485436a60a8052453487⟩,
  ⟨(38666, 19937, 0), 18, 0x55854582da7811613c02a⟩,
  ⟨(38666, 19937, 3), 18, 0x55854582daa685643b487⟩,
  ⟨(38666, 20224, 4), 18, 0x5590e56a5a13c0290c08d⟩,
  ⟨(38666, 20224, 8), 18, 0x18080982690e4590c1591aa⟩,
  ⟨(38666, 20224, 9), 18, 0x5585456a5a45402823430⟩,
  ⟨(38666, 20224, 11), 18, 0x1808098269141334d0311aa⟩,
  ⟨(38666, 30356, 0), 18, 0x5590e3311446a42622a0b⟩,
  ⟨(38666, 30356, 1), 18, 0x5590e3311446a2066a886⟩,
  ⟨(38666, 30356, 2), 18, 0x5590e3310e1821a821e08⟩,
  ⟨(38666, 30356, 3), 18, 0x5490e3404ed484c454164⟩,
  ⟨(38666, 30356, 4), 18, 0x5490e3334e1590c13c164⟩,
  ⟨(38666, 30356, 5), 18, 0x5590e35b4f02202869c89⟩,
]

private theorem anPrefixRepairWords59_checked :
    anPrefixRepairWords59.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords60 : List CosetSolutionWord := [
  ⟨(38666, 30356, 6), 18, 0x5590e3310e1821a681c86⟩,
  ⟨(38666, 30356, 7), 18, 0x5590e3311446a42869c89⟩,
  ⟨(38666, 30356, 8), 18, 0x5590e3310e18248609e0b⟩,
  ⟨(38666, 30356, 9), 18, 0x5590e3310e18248882889⟩,
  ⟨(38666, 30356, 10), 18, 0x5490e340550435043c104⟩,
  ⟨(38666, 30356, 11), 18, 0x5490e3334e13410154104⟩,
  ⟨(38666, 31076, 0), 18, 0x558545334e15911051124⟩,
  ⟨(38666, 31076, 3), 18, 0x558545404ed484c454164⟩,
  ⟨(38682, 2537, 11), 18, 0x5590e54110d310cd0ada6⟩,
  ⟨(38682, 3137, 11), 18, 0x1102c0cd029a4404ed48541⟩,
  ⟨(38682, 4816, 3), 18, 0x5485456a607691213b487⟩,
  ⟨(38682, 4816, 8), 18, 0x5485456a607691215402a⟩,
  ⟨(38682, 4821, 11), 18, 0x5590e36a607691215402a⟩,
  ⟨(38682, 20228, 8), 18, 0x55854581a0a691643c087⟩,
  ⟨(38682, 25244, 8), 18, 0xc05090d12c29821aa0b4ed⟩,
  ⟨(38682, 30352, 8), 18, 0x434114569a0a690c13c027⟩,
]

private theorem anPrefixRepairWords60_checked :
    anPrefixRepairWords60.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords61 : List CosetSolutionWord := [
  ⟨(38682, 30357, 3), 18, 0x5590e5311446a42622a0b⟩,
  ⟨(38682, 30357, 11), 18, 0x5490e5334e13410154104⟩,
  ⟨(38868, 20371, 2), 18, 0x1238156d134e43342623530⟩,
  ⟨(38868, 20371, 4), 18, 0xe2305ab098498048980489⟩,
  ⟨(38879, 3590, 9), 18, 0xeb1a80b680c4818286c141⟩,
  ⟨(38879, 3590, 10), 18, 0x1808098224144818896a5a1⟩,
  ⟨(39030, 7416, 11), 18, 0xc4501403b4a781a030a489⟩,
  ⟨(39266, 19337, 0), 18, 0x1c2801c2306092348782207⟩,
  ⟨(39266, 19337, 1), 18, 0x55854581890391a92402d⟩,
  ⟨(39266, 19337, 10), 18, 0x5585436a42723564684ed⟩,
  ⟨(39266, 19337, 11), 18, 0x1223816d110ed41110485a7⟩,
  ⟨(39266, 19340, 1), 18, 0x558543819a15402923490⟩,
  ⟨(39266, 19340, 4), 18, 0x5585456a08a0b56169150⟩,
  ⟨(39266, 19340, 9), 18, 0x5490e56a42a0c1618114d⟩,
  ⟨(39266, 19340, 10), 18, 0x5585456a607804c169150⟩,
  ⟨(39266, 19340, 11), 18, 0xd0512070b54140c46189a3⟩,
]

private theorem anPrefixRepairWords61_checked :
    anPrefixRepairWords61.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords62 : List CosetSolutionWord := [
  ⟨(39266, 30352, 1), 18, 0x43411436ac870b501690f0⟩,
  ⟨(39266, 30352, 3), 18, 0x1005090a815b041161304e1⟩,
  ⟨(39266, 30352, 4), 18, 0x43304e36ae0781121810ed⟩,
  ⟨(39266, 30352, 8), 18, 0xc05090d01c28811a443429⟩,
  ⟨(39266, 30352, 9), 18, 0x43304e5821a43c08b2402d⟩,
  ⟨(39266, 30352, 10), 18, 0x43304e3698270c101810ed⟩,
  ⟨(39266, 30352, 11), 18, 0x1645408a8054d4140828205⟩,
  ⟨(39266, 30353, 8), 18, 0x43304e36ae0a685243c087⟩,
  ⟨(39266, 35368, 11), 18, 0x43304e5821aa685613b487⟩,
  ⟨(39268, 7384, 0), 18, 0xeb134074b44d825a148609⟩,
  ⟨(39268, 7384, 3), 18, 0xb0b5305b54d200e05c1ab⟩,
  ⟨(39268, 7384, 5), 18, 0x6768605500cd09a0181121⟩,
  ⟨(39268, 7384, 11), 18, 0xab099654156d1c0f050546⟩,
  ⟨(39268, 18404, 0), 18, 0x3315a2589014c0cb2360b⟩,
  ⟨(39268, 18404, 3), 18, 0x3315a25892d4850968486⟩,
  ⟨(39268, 18404, 7), 18, 0x70b444501216a82922c8d⟩,
]

private theorem anPrefixRepairWords62_checked :
    anPrefixRepairWords62.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords63 : List CosetSolutionWord := [
  ⟨(39273, 5887, 1), 18, 0x1238156d125a8512046ac2d⟩,
  ⟨(39273, 5887, 4), 18, 0x1238156d12026806044282d⟩,
  ⟨(39273, 5887, 10), 18, 0x1c2801c04b4296850d44130⟩,
  ⟨(39273, 16680, 7), 18, 0x18080982410c15c0f040488⟩,
  ⟨(39273, 16680, 9), 18, 0x18080982410c13054443609⟩,
  ⟨(39273, 21981, 0), 18, 0xc038d10299ab0aa0a23608⟩,
  ⟨(39273, 21981, 1), 18, 0xd0a80a11da8810d05b42d⟩,
  ⟨(39273, 21981, 2), 18, 0xc038d102a150404e123609⟩,
  ⟨(39273, 21981, 4), 18, 0xc038d10299a6090e153609⟩,
  ⟨(39273, 21981, 6), 17, 0x601c68814cd4c14123608⟩,
  ⟨(39273, 21981, 10), 17, 0x601c68814cd5848d81e06⟩,
  ⟨(39273, 21981, 11), 18, 0xc038d10299a6091a70a9a9⟩,
  ⟨(39273, 24237, 3), 17, 0x62c068680f02356d0a1a6⟩,
  ⟨(39273, 26896, 3), 18, 0x1c17ae204b0d03402a6ac90⟩,
  ⟨(39276, 22744, 0), 18, 0x2711c8a808d0385245b50d⟩,
  ⟨(39276, 22744, 3), 18, 0x2711c8a809643c12d5852d⟩,
]

private theorem anPrefixRepairWords63_checked :
    anPrefixRepairWords63.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWordsPart7 : List CosetSolutionWord :=
  anPrefixRepairWords56 ++
  anPrefixRepairWords57 ++
  anPrefixRepairWords58 ++
  anPrefixRepairWords59 ++
  anPrefixRepairWords60 ++
  anPrefixRepairWords61 ++
  anPrefixRepairWords62 ++
  anPrefixRepairWords63

theorem anPrefixRepairWordsPart7_checked : anPrefixRepairWordsPart7.all (CosetSolutionWord.check [13, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, anPrefixRepairWordsPart7,
    anPrefixRepairWords56_checked,
    anPrefixRepairWords57_checked,
    anPrefixRepairWords58_checked,
    anPrefixRepairWords59_checked,
    anPrefixRepairWords60_checked,
    anPrefixRepairWords61_checked,
    anPrefixRepairWords62_checked,
    anPrefixRepairWords63_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
