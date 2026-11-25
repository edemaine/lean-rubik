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

def anPrefixRepairWords24 : List CosetSolutionWord := [
  ⟨(20106, 2879, 9), 18, 0x340da54142a2249059209⟩,
  ⟨(20106, 2879, 11), 18, 0x150395612186a034470400a⟩,
  ⟨(20106, 7812, 4), 18, 0x1c2801c03c0c45c0c44120b⟩,
  ⟨(20106, 7812, 6), 18, 0x1c2801c03c16d340c44120b⟩,
  ⟨(20111, 22728, 0), 18, 0x43411450a08d534c1404c1⟩,
  ⟨(20111, 22728, 1), 18, 0x5590e5411ab0a60869144⟩,
  ⟨(20111, 22728, 3), 18, 0x1c2801c26ac2b240ed8260a⟩,
  ⟨(20111, 22728, 4), 18, 0x1c2801c2699ab80541221a7⟩,
  ⟨(20111, 22728, 6), 18, 0x43411450a604510cd43561⟩,
  ⟨(20111, 22728, 9), 18, 0x5590e54c086225a8804e4⟩,
  ⟨(20111, 22728, 11), 18, 0x5590e5411ab0a08969144⟩,
  ⟨(20111, 26215, 7), 18, 0x1c2801c26a1505c08b81db0⟩,
  ⟨(20111, 26215, 8), 18, 0x1c2801c0811645b48b09c8d⟩,
  ⟨(20111, 26215, 9), 18, 0x1c2801c081164312062288d⟩,
  ⟨(20111, 28039, 1), 18, 0x558543685013288b0a08a⟩,
  ⟨(20111, 28039, 4), 18, 0x55854534089098296c027⟩,
]

private theorem anPrefixRepairWords24_checked :
    anPrefixRepairWords24.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords25 : List CosetSolutionWord := [
  ⟨(20111, 28039, 10), 18, 0x558543685013ae0b6a427⟩,
  ⟨(20130, 3820, 1), 18, 0xe4380e168da13ac8143541⟩,
  ⟨(20130, 3820, 3), 18, 0x5585456a5a43b48968604⟩,
  ⟨(20130, 3820, 8), 18, 0x5590e36a1a7685100c141⟩,
  ⟨(20130, 3820, 10), 18, 0x18080982690e4591705b42a⟩,
  ⟨(20130, 9451, 2), 18, 0x14450941695a1520815b4e1⟩,
  ⟨(20130, 9451, 3), 18, 0x43404e3699a45348668604⟩,
  ⟨(20130, 9451, 7), 18, 0x1c2801c0691444111043427⟩,
  ⟨(20130, 9451, 11), 18, 0x4331145699a769170240e4⟩,
  ⟨(20130, 26193, 0), 18, 0x5590e56a607691100b4e1⟩,
  ⟨(20130, 26193, 2), 18, 0x5485456a2082342680504⟩,
  ⟨(20130, 26193, 3), 18, 0x558543819a45402681204⟩,
  ⟨(20130, 26193, 6), 18, 0x5485456a42a235300b544⟩,
  ⟨(20130, 26193, 7), 18, 0x5485436a0870b5305120a⟩,
  ⟨(20130, 26193, 8), 18, 0x5585456a5a60c0890c104⟩,
  ⟨(20130, 26193, 9), 18, 0x5485436a08a2412d505a7⟩,
]

private theorem anPrefixRepairWords25_checked :
    anPrefixRepairWords25.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords26 : List CosetSolutionWord := [
  ⟨(20130, 26193, 11), 18, 0x5485456a20a6850d240e4⟩,
  ⟨(20130, 26942, 0), 18, 0x5590e35b4f0225a681c8b⟩,
  ⟨(20130, 26942, 1), 18, 0x5590e3311446a2066a88b⟩,
  ⟨(20130, 26942, 3), 18, 0x5590e3310e1824860a9a6⟩,
  ⟨(20130, 26942, 6), 18, 0x5590e3310e1821a681c8b⟩,
  ⟨(20130, 26942, 8), 18, 0x5590e35b54d0a6066a88b⟩,
  ⟨(20130, 26942, 9), 18, 0x5590e3310e18248882888⟩,
  ⟨(20130, 26942, 10), 18, 0x5590e35b54d0a60809da9⟩,
  ⟨(20130, 26942, 11), 18, 0x5590e3311446a42621da6⟩,
  ⟨(20663, 29833, 3), 18, 0xc580d0d134cd3402d0a607⟩,
  ⟨(20663, 29833, 8), 18, 0x5490e35b5413408968504⟩,
  ⟨(21388, 850, 0), 18, 0xc56892d18524534886a604⟩,
  ⟨(21388, 6494, 3), 18, 0x18080982405214348d59121⟩,
  ⟨(21388, 6494, 5), 18, 0x18080982405104b48d59121⟩,
  ⟨(21388, 6494, 8), 18, 0xc05090d02c8a0c028690d0⟩,
  ⟨(21388, 6494, 10), 18, 0x18080982405214348d34101⟩,
]

private theorem anPrefixRepairWords26_checked :
    anPrefixRepairWords26.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords27 : List CosetSolutionWord := [
  ⟨(21393, 5771, 3), 18, 0xc580d0d134290c10181d6d⟩,
  ⟨(21407, 2224, 0), 18, 0x1c2801c26ac296c1446adaa⟩,
  ⟨(21407, 2224, 1), 18, 0x1c2801c2699a86c0e182e07⟩,
  ⟨(21407, 2224, 4), 18, 0x1c2801c2699a869c305c0f0⟩,
  ⟨(21407, 2224, 8), 18, 0x5590e5411ab0a089690e1⟩,
  ⟨(21407, 2224, 9), 18, 0x5590e5411a66a42980541⟩,
  ⟨(21407, 2224, 11), 18, 0x5590e5411a66a208690e1⟩,
  ⟨(21407, 8085, 0), 18, 0x1c2801c024170334875c150⟩,
  ⟨(21407, 8085, 5), 18, 0xc56892d2988b0b4f00b4cd⟩,
  ⟨(21407, 13005, 7), 18, 0x1c2801c2699a882830334ed⟩,
  ⟨(21407, 13005, 8), 18, 0x1c2801c26ac27491a6829b0⟩,
  ⟨(21407, 23632, 1), 18, 0x558543685013288b0a087⟩,
  ⟨(21407, 23632, 4), 18, 0x55854534089098296c02a⟩,
  ⟨(21407, 23632, 10), 18, 0x558543685013ae0b6a42a⟩,
  ⟨(21856, 2272, 3), 17, 0x62c068681b00a5ab699b0⟩,
  ⟨(21856, 2272, 7), 18, 0xd04102684aa29e09690cd⟩,
]

private theorem anPrefixRepairWords27_checked :
    anPrefixRepairWords27.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords28 : List CosetSolutionWord := [
  ⟨(21973, 12531, 6), 18, 0x5490e30c0c13360669104⟩,
  ⟨(21973, 12531, 8), 18, 0x55854582e013c086811a1⟩,
  ⟨(21973, 12531, 10), 18, 0x2711e013b40769881434e1⟩,
  ⟨(21973, 12542, 1), 17, 0x802846688896ada14c087⟩,
  ⟨(21973, 12542, 4), 18, 0x5585458182d3860b68601⟩,
  ⟨(21973, 12542, 6), 18, 0x5490e36a0290912d09830⟩,
  ⟨(21973, 12542, 7), 18, 0x5585436a4292402669101⟩,
  ⟨(21973, 12542, 10), 18, 0xca2a8668150d3402b6914d⟩,
  ⟨(21973, 17457, 2), 18, 0xc56892d1c08d4116182da4⟩,
  ⟨(21973, 17457, 5), 18, 0x43404e38242d5060868601⟩,
  ⟨(21973, 17457, 7), 18, 0xe919ca980d6d4c028690ed⟩,
  ⟨(21973, 17457, 9), 18, 0x4331145699a66c0c46a030⟩,
  ⟨(21973, 17457, 10), 18, 0x43304e56ac2a2416d24141⟩,
  ⟨(21973, 17460, 7), 18, 0x2a02a0153447824815c0e1⟩,
  ⟨(21973, 17460, 9), 18, 0x43311450c110484890b4c4⟩,
  ⟨(21973, 17460, 11), 18, 0x43404e38220154089811a1⟩,
]

private theorem anPrefixRepairWords28_checked :
    anPrefixRepairWords28.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords29 : List CosetSolutionWord := [
  ⟨(22083, 3878, 2), 18, 0x1623812d125b00ae0609db0⟩,
  ⟨(22083, 3878, 7), 18, 0x1625153019830384d04120a⟩,
  ⟨(22090, 28186, 4), 18, 0x1c90346670d013408823541⟩,
  ⟨(22090, 28186, 6), 18, 0x1c90346670d2d5c08823541⟩,
  ⟨(22090, 28186, 8), 18, 0x1c90346670d01591a923541⟩,
  ⟨(22161, 37308, 7), 18, 0x5585450b530404880c104⟩,
  ⟨(22180, 4360, 9), 18, 0x6d01c4a0285001a0d440e1⟩,
  ⟨(22456, 28777, 6), 18, 0xad1280711c1012081340e4⟩,
  ⟨(22743, 3828, 6), 18, 0x55854582c270b4cd5060a⟩,
  ⟨(22743, 9435, 9), 18, 0x43404e38202a0b52d38607⟩,
  ⟨(22833, 22684, 6), 18, 0x43304e5698872350d51207⟩,
  ⟨(22833, 36556, 7), 18, 0x5590e34b60b8056d50524⟩,
  ⟨(22883, 22420, 5), 18, 0x10a29c48689416988b0b4cd⟩,
  ⟨(22883, 22420, 9), 18, 0x10a29c48689416ada60b4cd⟩,
  ⟨(22887, 4020, 9), 18, 0xf02ac24480ed2400a09da5⟩,
  ⟨(23388, 25696, 4), 18, 0x1c2801c2534eb2202d240c1⟩,
]

private theorem anPrefixRepairWords29_checked :
    anPrefixRepairWords29.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords30 : List CosetSolutionWord := [
  ⟨(23572, 2968, 2), 18, 0x2944027691026a408688c2⟩,
  ⟨(23572, 2968, 3), 18, 0x1c2801c0229a9820300c101⟩,
  ⟨(23609, 22873, 8), 18, 0x18080980591a60920b0adab⟩,
  ⟨(23618, 4221, 8), 18, 0x5590e3819aa691015408a⟩,
  ⟨(23618, 4820, 11), 18, 0x5585436a4266c0cd225a4⟩,
  ⟨(23618, 4821, 2), 18, 0x5590e56a08a0b56169150⟩,
  ⟨(23618, 4821, 3), 18, 0x2719c87809048220182488⟩,
  ⟨(23618, 4821, 5), 18, 0x5590e3819a15402923490⟩,
  ⟨(23618, 4821, 6), 18, 0x5585456a5a60c089234cd⟩,
  ⟨(23618, 4821, 7), 18, 0x5485456a42a0c1618114d⟩,
  ⟨(23618, 4821, 8), 18, 0x1613c027810ed40c4b18a03⟩,
  ⟨(23618, 4821, 11), 18, 0xc580d0d1288d0c1046ac89⟩,
  ⟨(23618, 36089, 2), 18, 0x43304e5821a1540860b490⟩,
  ⟨(23618, 36089, 5), 18, 0x43404e36ac870b501690f0⟩,
  ⟨(23618, 36089, 6), 18, 0x4331143698270c101810ed⟩,
  ⟨(23618, 36089, 7), 18, 0x4331145821a43c08b2402d⟩,
]

private theorem anPrefixRepairWords30_checked :
    anPrefixRepairWords30.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords31 : List CosetSolutionWord := [
  ⟨(23618, 36089, 8), 18, 0x10483504691704140628203⟩,
  ⟨(23618, 36092, 0), 18, 0x1808098044086685aa21a0a⟩,
  ⟨(23618, 36092, 2), 18, 0x43304e38202d512060c02d⟩,
  ⟨(23618, 36092, 7), 18, 0x43304e56ac282342b8110d⟩,
  ⟨(23618, 36092, 8), 18, 0xc05090d0114d59170305aa⟩,
  ⟨(23620, 5881, 1), 18, 0xd21c0702c2a82a0881101⟩,
  ⟨(23620, 5881, 5), 18, 0xd21c07019a14b42659161⟩,
  ⟨(23620, 12304, 0), 18, 0xd21c0702c903b60881890⟩,
  ⟨(23620, 12304, 2), 18, 0xd21c0701a015048981890⟩,
  ⟨(23620, 12304, 4), 18, 0x769202509302248d0b50a⟩,
  ⟨(23620, 12304, 6), 18, 0x72400a0112481d64805a6⟩,
  ⟨(23620, 12304, 7), 18, 0xd0a8b01856d21a0169104⟩,
  ⟨(23620, 12304, 8), 18, 0xd21c07025b0511a681890⟩,
  ⟨(23620, 12304, 10), 18, 0xe0511a5534492354d825a6⟩,
  ⟨(23620, 13005, 3), 18, 0xd0a80a129a1585ab22e01⟩,
  ⟨(23620, 16686, 2), 18, 0x1c2801c0591418220982c2b⟩,
]

private theorem anPrefixRepairWords31_checked :
    anPrefixRepairWords31.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWordsPart3 : List CosetSolutionWord :=
  anPrefixRepairWords24 ++
  anPrefixRepairWords25 ++
  anPrefixRepairWords26 ++
  anPrefixRepairWords27 ++
  anPrefixRepairWords28 ++
  anPrefixRepairWords29 ++
  anPrefixRepairWords30 ++
  anPrefixRepairWords31

theorem anPrefixRepairWordsPart3_checked : anPrefixRepairWordsPart3.all (CosetSolutionWord.check [13, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, anPrefixRepairWordsPart3,
    anPrefixRepairWords24_checked,
    anPrefixRepairWords25_checked,
    anPrefixRepairWords26_checked,
    anPrefixRepairWords27_checked,
    anPrefixRepairWords28_checked,
    anPrefixRepairWords29_checked,
    anPrefixRepairWords30_checked,
    anPrefixRepairWords31_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
