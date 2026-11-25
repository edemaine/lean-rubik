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

def anPrefixRepairWords48 : List CosetSolutionWord := [
  ⟨(30503, 29833, 10), 18, 0x1c2801c04b4296850d48521⟩,
  ⟨(30503, 40168, 9), 18, 0xc038d102a1503048d82826⟩,
  ⟨(30503, 40168, 11), 18, 0xc038d1029d243048d81dab⟩,
  ⟨(30528, 2959, 1), 18, 0xf029824581a1509a438150⟩,
  ⟨(30528, 2959, 10), 18, 0x45595a358e0622c282182b⟩,
  ⟨(30572, 2332, 3), 18, 0x43304e36ae0a6850d0c0e4⟩,
  ⟨(30572, 2332, 10), 18, 0xe1336096a84a805a082a07⟩,
  ⟨(30572, 13356, 0), 18, 0x5585456a607805700b4e1⟩,
  ⟨(30842, 12540, 3), 18, 0x548545819aa804d024141⟩,
  ⟨(30842, 17451, 3), 18, 0x43304e3825a780530240e1⟩,
  ⟨(31032, 34121, 0), 18, 0x340da541609225a60a488⟩,
  ⟨(31032, 34121, 2), 18, 0x340da54160922026825a9⟩,
  ⟨(31032, 34121, 4), 18, 0x1501a424409a1381a45094d⟩,
  ⟨(31032, 34121, 5), 18, 0x340da5416086a20b6a088⟩,
  ⟨(31220, 7260, 3), 18, 0x5590e5819a78052d51207⟩,
  ⟨(31220, 7260, 9), 18, 0x5590e56a430391a6685a1⟩,
]

private theorem anPrefixRepairWords48_checked :
    anPrefixRepairWords48.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords49 : List CosetSolutionWord := [
  ⟨(31220, 7260, 11), 18, 0xe45b6061c0e4395a13b541⟩,
  ⟨(31220, 18148, 0), 18, 0x43304e369a0454028805a1⟩,
  ⟨(31274, 20399, 1), 18, 0x43304e34b50d311216a426⟩,
  ⟨(31274, 20399, 4), 18, 0x43304e34b524591216a426⟩,
  ⟨(31274, 20399, 9), 18, 0x18378625609104850d5c121⟩,
  ⟨(31274, 22428, 0), 18, 0x43304e35860922da8099ab⟩,
  ⟨(31274, 22428, 2), 18, 0x43304e33342981a0981826⟩,
  ⟨(31274, 22428, 9), 18, 0x43304e33342822da8099ab⟩,
  ⟨(31274, 22428, 10), 18, 0x43304e358608699a8099ab⟩,
  ⟨(31281, 7368, 0), 18, 0x43304e54c10d58608690e1⟩,
  ⟨(31281, 7368, 3), 18, 0x43411455b5644b48669141⟩,
  ⟨(31281, 7368, 4), 18, 0x4341145311704348669141⟩,
  ⟨(31281, 7368, 5), 18, 0xd0a8b02ac304402d22e01⟩,
  ⟨(31281, 7368, 9), 18, 0x43304e54112d3342980541⟩,
  ⟨(31281, 7368, 10), 18, 0x43304e54c10d3342980541⟩,
  ⟨(31281, 7368, 11), 18, 0x43304e54110130608690e1⟩,
]

private theorem anPrefixRepairWords49_checked :
    anPrefixRepairWords49.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords50 : List CosetSolutionWord := [
  ⟨(31281, 18391, 2), 18, 0x43304e5584905c1100a087⟩,
  ⟨(31281, 18391, 4), 18, 0x43304e5336015852d2202a⟩,
  ⟨(31281, 18391, 8), 18, 0xd0a80a110cd0a5a650490⟩,
  ⟨(31281, 39271, 1), 18, 0x43405b0508cd0a1ab0a487⟩,
  ⟨(31281, 39271, 9), 18, 0x5590e5440268056133541⟩,
  ⟨(31281, 39271, 10), 18, 0x5590e544026804cd5b541⟩,
  ⟨(31284, 30045, 0), 17, 0x385a568d6d5060b81164⟩,
  ⟨(31284, 30045, 5), 17, 0x385a568cc43c08b234c4⟩,
  ⟨(31284, 38493, 0), 18, 0x870c161380cd505614b488⟩,
  ⟨(31284, 38493, 2), 18, 0x870c1613813039101405a9⟩,
  ⟨(31284, 38493, 3), 18, 0x870c16138130391014b488⟩,
  ⟨(31284, 38493, 5), 18, 0x870c16138161540c14b488⟩,
  ⟨(31284, 38493, 11), 18, 0x870c16138161540c1405a9⟩,
  ⟨(31290, 4012, 5), 18, 0xd04100516054342b2402a⟩,
  ⟨(31290, 4012, 9), 18, 0x20a395a0511a04902822a05⟩,
  ⟨(31290, 9009, 0), 17, 0x62b4496960a22486225a1⟩,
]

private theorem anPrefixRepairWords50_checked :
    anPrefixRepairWords50.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords51 : List CosetSolutionWord := [
  ⟨(31290, 9009, 4), 18, 0xc56892d2c1443ac2b821a1⟩,
  ⟨(31290, 9009, 7), 17, 0x62b449696070a42b821a1⟩,
  ⟨(31290, 9009, 8), 18, 0xc56892d2a8876ac2b821a1⟩,
  ⟨(31290, 9009, 9), 18, 0xc56892d2c1444916d329a1⟩,
  ⟨(31290, 9009, 11), 17, 0x62b449696070a206821a1⟩,
  ⟨(31295, 30856, 2), 18, 0x2711c8a809013c0cd33524⟩,
  ⟨(31295, 30856, 3), 18, 0x2719c87809043b564434c4⟩,
  ⟨(31295, 30856, 9), 18, 0x2711c8a809645350431104⟩,
  ⟨(31295, 30856, 11), 18, 0x2711c8a8092d384c431104⟩,
  ⟨(31295, 37217, 2), 17, 0x71a83019da3490302182b⟩,
  ⟨(31295, 37217, 5), 18, 0xaa686033816d805a622e04⟩,
  ⟨(31295, 37217, 8), 18, 0x4a0b44a128888110143601⟩,
  ⟨(31364, 7816, 11), 18, 0x8a201a182867825a4805a1⟩,
  ⟨(31634, 13358, 0), 18, 0x548543819aa804d024141⟩,
  ⟨(31634, 13358, 11), 18, 0x5590e382daa684d0240e4⟩,
  ⟨(31634, 18153, 0), 18, 0x43304e5825a780530240e1⟩,
]

private theorem anPrefixRepairWords51_checked :
    anPrefixRepairWords51.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords52 : List CosetSolutionWord := [
  ⟨(31634, 18153, 8), 18, 0x43304e3821a7685305120a⟩,
  ⟨(31634, 30939, 7), 18, 0x43304e36ac270b4d0505a7⟩,
  ⟨(31634, 30940, 10), 18, 0x4331145698870c0d03860a⟩,
  ⟨(31634, 40092, 10), 18, 0x5585456a48a0c13050607⟩,
  ⟨(31634, 40099, 7), 18, 0x5590e36a02a0b530385aa⟩,
  ⟨(31940, 35760, 0), 18, 0x4a69205694c1699a7485a1⟩,
  ⟨(32472, 21224, 4), 18, 0x1c2801c2535104920169d30⟩,
  ⟨(32660, 17795, 6), 18, 0x18961c2772d82441012410d⟩,
  ⟨(33050, 14372, 11), 18, 0x43404e382028234260c12d⟩,
  ⟨(33050, 37409, 8), 18, 0x558545819a60c0886856d⟩,
  ⟨(33066, 9357, 5), 18, 0x43404e56adaa68561804f0⟩,
  ⟨(33066, 9357, 6), 18, 0x4331145699a769161684ed⟩,
  ⟨(33066, 19341, 0), 18, 0x5490e36a0290912d0ae04⟩,
  ⟨(33066, 19341, 2), 18, 0x55854582e013c08b0c090⟩,
  ⟨(33066, 19341, 3), 18, 0x5490e36a5a80910181a04⟩,
  ⟨(33066, 19341, 7), 18, 0x5585436a209692060b510⟩,
]

private theorem anPrefixRepairWords52_checked :
    anPrefixRepairWords52.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords53 : List CosetSolutionWord := [
  ⟨(33066, 19341, 8), 18, 0x5585436a2080b48680530⟩,
  ⟨(33066, 36088, 0), 18, 0x43311456ac26090cd0a204⟩,
  ⟨(33066, 36088, 1), 18, 0x43304e5699aa80564804f0⟩,
  ⟨(33066, 36088, 3), 18, 0x4331145699ab0916182604⟩,
  ⟨(33066, 36088, 10), 18, 0x4331145699ab090cd0a204⟩,
  ⟨(33066, 36088, 11), 18, 0x43404e569826240280b570⟩,
  ⟨(33066, 39808, 4), 18, 0x5585436a1a76850180550⟩,
  ⟨(33066, 39808, 9), 18, 0x5490e36a5aa691016854d⟩,
  ⟨(33468, 16686, 3), 18, 0x5490e5685044416134150⟩,
  ⟨(33479, 15125, 2), 18, 0x5490e3334292352d410f0⟩,
  ⟨(33479, 15125, 10), 18, 0x43304e369170341014c0f0⟩,
  ⟨(33479, 31649, 0), 18, 0x70b4ad2c0eb0b4d033424⟩,
  ⟨(33479, 31649, 11), 18, 0x54854340490440c16ae07⟩,
  ⟨(33479, 32297, 11), 18, 0xd21c0713550336016a428⟩,
  ⟨(33479, 40173, 5), 18, 0x5590e3491213402824150⟩,
  ⟨(33479, 40173, 7), 18, 0x5590e3435303120924150⟩,
]

private theorem anPrefixRepairWords53_checked :
    anPrefixRepairWords53.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords54 : List CosetSolutionWord := [
  ⟨(33479, 40173, 8), 17, 0x62c068680f0234c46ac89⟩,
  ⟨(33479, 40173, 11), 18, 0xc580d0d01e046ada13a608⟩,
  ⟨(34608, 35527, 1), 18, 0x10038cd02a430505045b487⟩,
  ⟨(34608, 35527, 10), 18, 0x10038cd02a204541245b487⟩,
  ⟨(34800, 4351, 0), 17, 0x25160909103501a2515a1⟩,
  ⟨(34850, 17657, 3), 18, 0x18080982226013ac2b81da1⟩,
  ⟨(34852, 30861, 11), 18, 0x7240b0199b00b541340eb⟩,
  ⟨(34857, 24216, 9), 18, 0x4a240702ada66850122088⟩,
  ⟨(34860, 3717, 11), 18, 0x4722a00509a4485a80a490⟩,
  ⟨(34871, 33048, 4), 18, 0xc580d0d02c275b42d221b0⟩,
  ⟨(34890, 4369, 4), 18, 0xe2305ab098498048980488⟩,
  ⟨(34890, 4369, 5), 18, 0x122389a4329a34402a6a026⟩,
  ⟨(34890, 4369, 7), 18, 0x45595a35956482c2469824⟩,
  ⟨(34890, 4369, 9), 18, 0xe2305ab098482360923609⟩,
  ⟨(34890, 4369, 10), 18, 0x1238156d134e43342623504⟩,
  ⟨(35644, 29136, 3), 18, 0x1238156d0352d4c02d09a0a⟩,
]

private theorem anPrefixRepairWords54_checked :
    anPrefixRepairWords54.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords55 : List CosetSolutionWord := [
  ⟨(35644, 29136, 11), 18, 0x4331145434e14c08668564⟩,
  ⟨(36460, 2229, 0), 18, 0x180809806a0266c0e46a1a7⟩,
  ⟨(36460, 2229, 2), 18, 0x180809806a5ab6c1418220a⟩,
  ⟨(36460, 2229, 5), 18, 0x180809806a5a6090f02260a⟩,
  ⟨(36460, 2229, 6), 18, 0x4341143591a969826804e1⟩,
  ⟨(36460, 2229, 8), 18, 0x5590e30ac8d5412459124⟩,
  ⟨(36460, 2229, 11), 18, 0x5590e309a043912d31124⟩,
  ⟨(36460, 8080, 0), 18, 0x18080982241104b488540f0⟩,
  ⟨(36460, 8080, 4), 18, 0x72400a140f0304900a609⟩,
  ⟨(36460, 13000, 10), 18, 0x1808098069d704408881db0⟩,
  ⟨(36460, 13000, 11), 18, 0x180809806a026511a981db0⟩,
  ⟨(36460, 34965, 2), 18, 0x4331143484f04051022430⟩,
  ⟨(36460, 34965, 5), 18, 0x5590e3485a60b56d5b4e1⟩,
  ⟨(36460, 34965, 7), 18, 0x548543691104c0cd304e1⟩,
  ⟨(36468, 10222, 3), 18, 0x1238156d034260c1618214d⟩,
  ⟨(36479, 849, 3), 18, 0x1c2801c0335615b48d4c161⟩,
]

private theorem anPrefixRepairWords55_checked :
    anPrefixRepairWords55.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWordsPart6 : List CosetSolutionWord :=
  anPrefixRepairWords48 ++
  anPrefixRepairWords49 ++
  anPrefixRepairWords50 ++
  anPrefixRepairWords51 ++
  anPrefixRepairWords52 ++
  anPrefixRepairWords53 ++
  anPrefixRepairWords54 ++
  anPrefixRepairWords55

theorem anPrefixRepairWordsPart6_checked : anPrefixRepairWordsPart6.all (CosetSolutionWord.check [13, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, anPrefixRepairWordsPart6,
    anPrefixRepairWords48_checked,
    anPrefixRepairWords49_checked,
    anPrefixRepairWords50_checked,
    anPrefixRepairWords51_checked,
    anPrefixRepairWords52_checked,
    anPrefixRepairWords53_checked,
    anPrefixRepairWords54_checked,
    anPrefixRepairWords55_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
