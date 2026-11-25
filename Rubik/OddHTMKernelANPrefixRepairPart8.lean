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

def anPrefixRepairWords64 : List CosetSolutionWord := [
  ⟨(39276, 22744, 6), 18, 0x2711c8a8092d3856d5852d⟩,
  ⟨(39276, 22744, 11), 18, 0x2711c8a809013c0cd5852d⟩,
  ⟨(39276, 26228, 0), 17, 0x71a83019da3441a469a0b⟩,
  ⟨(39276, 26228, 2), 18, 0xe3506033b469092043050a⟩,
  ⟨(39276, 26228, 3), 18, 0x4a0b44a128890c12448490⟩,
  ⟨(39282, 2541, 0), 18, 0x43304e38220a8116153427⟩,
  ⟨(39282, 4216, 0), 18, 0x5590e5819aa691045402a⟩,
  ⟨(39282, 4216, 1), 18, 0x5585456a42d386062348d⟩,
  ⟨(39282, 4216, 3), 18, 0x5590e5819a78050153487⟩,
  ⟨(39282, 4216, 4), 18, 0x5590e382daa8110168550⟩,
  ⟨(39282, 4216, 8), 18, 0x5590e5819a7805013c02a⟩,
  ⟨(39282, 4216, 9), 18, 0x548543819a7805018054d⟩,
  ⟨(39282, 4216, 10), 18, 0x5590e3818872352168550⟩,
  ⟨(39282, 4216, 11), 18, 0x5590e5819aa691043b487⟩,
  ⟨(39282, 25944, 0), 18, 0x5490e36a1a7810c13b42a⟩,
  ⟨(39282, 25944, 11), 17, 0x2ac2a1b50d5b60b0b50d⟩,
]

private theorem anPrefixRepairWords64_checked :
    anPrefixRepairWords64.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords65 : List CosetSolutionWord := [
  ⟨(39282, 31076, 11), 18, 0x4331143821aa685645408a⟩,
  ⟨(39287, 5880, 2), 18, 0x4d2284a1202781e0b81161⟩,
  ⟨(39287, 5880, 4), 18, 0x4d2284a1202a6aa0b81161⟩,
  ⟨(39287, 12309, 0), 18, 0x4d2284a120905360b82490⟩,
  ⟨(39287, 12309, 1), 18, 0x4d2284a126013848682490⟩,
  ⟨(39287, 12309, 5), 18, 0x4a69200380d02188d0b4eb⟩,
  ⟨(39287, 12309, 7), 18, 0xe2684e2828ab82da96860a⟩,
  ⟨(39287, 12309, 9), 18, 0xd0a8b0184c482144805a9⟩,
  ⟨(39287, 12309, 10), 18, 0x72400a0110d2260169164⟩,
  ⟨(39287, 12309, 11), 18, 0x4d2284a119b0391a982490⟩,
  ⟨(39287, 13000, 3), 18, 0x4d09c4701da1405a822201⟩,
  ⟨(39287, 16687, 1), 18, 0x18080982410e182e0682028⟩,
  ⟨(39287, 16687, 9), 18, 0x18080982411446988622209⟩,
  ⟨(39287, 16687, 10), 18, 0x18080982411446988b6a609⟩,
  ⟨(39287, 33069, 3), 18, 0x1808098231130334cd540cd⟩,
  ⟨(39335, 2997, 6), 18, 0xad1280711c101260d5c141⟩,
]

private theorem anPrefixRepairWords65_checked :
    anPrefixRepairWords65.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords66 : List CosetSolutionWord := [
  ⟨(39428, 4024, 11), 18, 0x5590e5819aa691043b486⟩,
  ⟨(39513, 25821, 3), 18, 0x102a4471286b822014048b⟩,
  ⟨(39513, 25821, 10), 18, 0x1238156d01a0822db04c088⟩,
  ⟨(39727, 18452, 0), 18, 0x340e00488ca22e044c0e1⟩,
  ⟨(39727, 18452, 3), 18, 0x340e00488eb82c30440e1⟩,
  ⟨(39727, 18452, 9), 18, 0x340e0048901311a622a07⟩,
  ⟨(39727, 28632, 9), 18, 0xe2309ab82490040c442a04⟩,
  ⟨(39985, 34248, 11), 18, 0x1c2801c0534c15b5704402b⟩,
  ⟨(40019, 4747, 4), 18, 0xeb1a80b680e16a4880b52d⟩,
  ⟨(40019, 4747, 6), 18, 0xeb1a80b680e16a1a90b52d⟩,
  ⟨(40023, 22395, 6), 18, 0xed025b04c0070b40d09c04⟩,
  ⟨(40068, 31659, 10), 18, 0x43404e30b4d05848b0c164⟩,
  ⟨(40163, 4531, 9), 18, 0x5490e36a0870b5105120a⟩,
  ⟨(40163, 8740, 6), 18, 0x43311456ac8a0b57039207⟩,
]

private theorem anPrefixRepairWords66_checked :
    anPrefixRepairWords66.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWordsPart8 : List CosetSolutionWord :=
  anPrefixRepairWords64 ++
  anPrefixRepairWords65 ++
  anPrefixRepairWords66

theorem anPrefixRepairWordsPart8_checked : anPrefixRepairWordsPart8.all (CosetSolutionWord.check [13, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, anPrefixRepairWordsPart8,
    anPrefixRepairWords64_checked,
    anPrefixRepairWords65_checked,
    anPrefixRepairWords66_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
