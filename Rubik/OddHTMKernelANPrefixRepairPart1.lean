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

def anPrefixRepairWords8 : List CosetSolutionWord := [
  ⟨(10936, 34056, 11), 18, 0x5590e5819aa691043b48a⟩,
  ⟨(11268, 9723, 4), 18, 0x1c2440c0709300911021e08⟩,
  ⟨(11279, 33874, 9), 18, 0x1625153019830510cd405aa⟩,
  ⟨(11308, 39633, 6), 18, 0x10a29c486890d226066c0e1⟩,
  ⟨(11308, 39633, 7), 18, 0x1c2801c0240e482486699a1⟩,
  ⟨(11313, 9004, 1), 18, 0xc580d0d035444b429234d0⟩,
  ⟨(11313, 9004, 5), 18, 0x14044028820ab0b6060b60b⟩,
  ⟨(11524, 36582, 8), 18, 0x10a03448815b0334288188d⟩,
  ⟨(11524, 37206, 1), 18, 0x1c2801c0811645b4866a9a1⟩,
  ⟨(11529, 13783, 7), 18, 0x70b4ad2c0ca804c45c024⟩,
  ⟨(11529, 19303, 11), 18, 0xd0a8b02c10d0a02823490⟩,
  ⟨(11531, 7608, 11), 18, 0x1808098269141334d0311a7⟩,
  ⟨(11531, 9343, 2), 18, 0x5590e3310e18248881c29⟩,
  ⟨(11531, 9343, 7), 18, 0x5590e3310e1821a8229a8⟩,
  ⟨(11531, 14358, 0), 18, 0x558545334e1341013b501⟩,
  ⟨(11531, 22489, 8), 18, 0x1c2801c0690e14b530491aa⟩,
]

private theorem anPrefixRepairWords8_checked :
    anPrefixRepairWords8.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords9 : List CosetSolutionWord := [
  ⟨(11531, 37399, 0), 18, 0x55854582da7811613c027⟩,
  ⟨(11531, 39798, 1), 18, 0x54854382da43c08b2342d⟩,
  ⟨(11531, 39798, 10), 18, 0x5590e56a6076912169150⟩,
  ⟨(11532, 14478, 10), 18, 0xd0a80a110cd09d704b601⟩,
  ⟨(11532, 20118, 8), 18, 0x72400a1416d0ac2b23490⟩,
  ⟨(11535, 9918, 0), 18, 0x43304e3821aa811015402a⟩,
  ⟨(11535, 12631, 0), 18, 0x5585456a1aa811245408a⟩,
  ⟨(11535, 21894, 0), 18, 0x43304e3699a7690c13c02a⟩,
  ⟨(11535, 34063, 0), 18, 0x54854582da7811613c027⟩,
  ⟨(11543, 31639, 11), 18, 0xeb1340b80db04b42b8248d⟩,
  ⟨(11543, 32287, 2), 18, 0x180809806a0280c0c121c87⟩,
  ⟨(11551, 35661, 7), 18, 0x143099a14a02b29a040400b⟩,
  ⟨(11632, 30616, 2), 18, 0x68034b038a0069870488e1⟩,
  ⟨(11632, 30616, 3), 18, 0x453287002446691505b486⟩,
  ⟨(11887, 4389, 3), 17, 0x91c0ab689b0099a86a5b0⟩,
  ⟨(11887, 4389, 10), 18, 0x53a4b00a84a03524819aa⟩,
]

private theorem anPrefixRepairWords9_checked :
    anPrefixRepairWords9.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords10 : List CosetSolutionWord := [
  ⟨(12016, 3664, 1), 18, 0x1c2801c0534c131161405a6⟩,
  ⟨(12312, 3697, 0), 18, 0x4a240702b42b8248b6860a⟩,
  ⟨(12989, 21297, 4), 18, 0x5485450b50143608810c4⟩,
  ⟨(12989, 21297, 7), 18, 0x1c2801c231201220876c02b⟩,
  ⟨(12989, 21300, 2), 18, 0x100508cd024260b5016996d⟩,
  ⟨(12989, 21300, 11), 18, 0x55854581a07805700b4e4⟩,
  ⟨(12989, 21987, 1), 18, 0x1623812d118290b5616a12d⟩,
  ⟨(12989, 21987, 8), 18, 0x43311438220a6850d0c0e1⟩,
  ⟨(12989, 21998, 5), 18, 0x43304e30b4cd5848b0c104⟩,
  ⟨(12989, 21998, 10), 18, 0x18080980311b0534266c026⟩,
  ⟨(13024, 20776, 10), 18, 0xe50a5a1598281a60414048⟩,
  ⟨(13070, 8530, 2), 18, 0xe450a0621c4b82a045910d⟩,
  ⟨(13070, 8530, 7), 18, 0x340da5416086a20b6a608⟩,
  ⟨(13075, 30398, 5), 18, 0xe4389a8228688182822428⟩,
  ⟨(13075, 30398, 8), 17, 0xa2286d59140341414b4cd⟩,
  ⟨(13075, 30398, 9), 18, 0xe4389a82286882e086a609⟩,
]

private theorem anPrefixRepairWords10_checked :
    anPrefixRepairWords10.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords11 : List CosetSolutionWord := [
  ⟨(13199, 2340, 5), 18, 0x43304e56988a0c1103920a⟩,
  ⟨(13199, 15084, 2), 18, 0x5590e3404868056d39121⟩,
  ⟨(13548, 35536, 3), 18, 0x101415096a46d0b521591a6⟩,
  ⟨(13548, 35536, 7), 18, 0xc580d0d12086221b0591a6⟩,
  ⟨(13707, 35447, 1), 17, 0xa21c10584e2590ed434cd⟩,
  ⟨(13707, 35447, 10), 18, 0x45595a358e0b6ae0869a0b⟩,
  ⟨(13714, 8409, 4), 18, 0xe4395a821c46821304352d⟩,
  ⟨(13714, 8409, 6), 18, 0xe4395a60a80b82a045910d⟩,
  ⟨(13714, 8409, 11), 18, 0xe4395a60a80609c8d3110d⟩,
  ⟨(13759, 20661, 1), 18, 0xc569203541a44b52382c67⟩,
  ⟨(13759, 20661, 3), 18, 0x33a4b0118080b4e44b489⟩,
  ⟨(13798, 21298, 1), 17, 0x802846688896ada14c08a⟩,
  ⟨(13798, 21298, 2), 18, 0x5585436a4286920b80504⟩,
  ⟨(13798, 21298, 5), 18, 0x5490e36a0286c1102188d⟩,
  ⟨(13798, 21298, 9), 18, 0x5585458182d511ab811a4⟩,
  ⟨(13798, 21298, 10), 18, 0x5585436a2080b48680504⟩,
]

private theorem anPrefixRepairWords11_checked :
    anPrefixRepairWords11.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords12 : List CosetSolutionWord := [
  ⟨(13798, 21307, 1), 18, 0x100508cd0360982e044c02a⟩,
  ⟨(13798, 21307, 5), 18, 0x5490e30c0c15848b80501⟩,
  ⟨(13798, 21307, 8), 18, 0x55854582e015342668604⟩,
  ⟨(13798, 21988, 2), 18, 0x1623812d136068220434027⟩,
  ⟨(13798, 21988, 4), 18, 0x43311450c11043608240c1⟩,
  ⟨(13798, 21988, 11), 18, 0x43404e3822013b42968604⟩,
  ⟨(13798, 22007, 1), 18, 0x43304e56ac270b5700b544⟩,
  ⟨(13798, 22007, 2), 17, 0xb11c09680866a1a134087⟩,
  ⟨(13798, 22007, 4), 18, 0x4331145699ab091618208d⟩,
  ⟨(13798, 22007, 6), 18, 0x43404e38242d391a8811a4⟩,
  ⟨(13798, 22007, 7), 18, 0x43404e56ae066920880564⟩,
  ⟨(13828, 14275, 1), 18, 0x43404e30b4d03360623561⟩,
  ⟨(14073, 30501, 5), 18, 0x180809803b4c15920169d61⟩,
  ⟨(14468, 4392, 0), 18, 0xc038d1029d243048d82a0b⟩,
  ⟨(15432, 2715, 0), 18, 0x12181a0983540685626a488⟩,
  ⟨(15432, 2715, 1), 18, 0xed021b049e02505a580543⟩,
]

private theorem anPrefixRepairWords12_checked :
    anPrefixRepairWords12.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords13 : List CosetSolutionWord := [
  ⟨(15432, 2715, 7), 18, 0x4330e01380e2819a13282a⟩,
  ⟨(15452, 26394, 0), 18, 0x4559602300cd4c087484f0⟩,
  ⟨(15452, 36903, 9), 18, 0x1808098221da6819a16856d⟩,
  ⟨(15768, 31870, 9), 18, 0x1c67282a621c05c1612416d⟩,
  ⟨(15842, 4800, 4), 18, 0x5590e582e043b42623430⟩,
  ⟨(15842, 4800, 9), 18, 0x55854582e015342b0c08d⟩,
  ⟨(15842, 4800, 11), 18, 0x5490e30c0c13360669130⟩,
  ⟨(15842, 14977, 0), 18, 0x434048b6894d09e0082827⟩,
  ⟨(15842, 14977, 8), 18, 0x4331145699a66c0c46a5a1⟩,
  ⟨(15842, 14977, 11), 18, 0x43311456ac2b6c170221a1⟩,
  ⟨(15842, 30337, 5), 18, 0x4331145699a76916168550⟩,
  ⟨(15842, 30337, 6), 18, 0x43304e382601534882408d⟩,
  ⟨(15842, 30337, 8), 18, 0x43311450c1214b609690d0⟩,
  ⟨(15842, 32256, 0), 17, 0x299b05b44d386072b42a⟩,
  ⟨(15842, 32256, 8), 18, 0x5490e36a0286c11022da1⟩,
  ⟨(15842, 32256, 11), 18, 0x5490e36a5a96c124699a1⟩,
]

private theorem anPrefixRepairWords13_checked :
    anPrefixRepairWords13.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords14 : List CosetSolutionWord := [
  ⟨(15858, 4201, 8), 18, 0x54854582e0b6c16482201⟩,
  ⟨(15858, 14352, 0), 18, 0x43404893c0a78054d2a88d⟩,
  ⟨(15858, 14352, 8), 18, 0x43304e30b4cd336062352d⟩,
  ⟨(15858, 14352, 11), 18, 0x43304e30b5615b60b8110d⟩,
  ⟨(15858, 35352, 11), 18, 0x43304e3822086c10482e01⟩,
  ⟨(15858, 37393, 0), 18, 0x53360b3c010385a71c087⟩,
  ⟨(15858, 37393, 8), 18, 0x5485450b501436088116d⟩,
  ⟨(15858, 37393, 11), 18, 0x5485450b52d4b609234cd⟩,
  ⟨(15888, 8153, 0), 18, 0x14138e0821c48829a14c104⟩,
  ⟨(15888, 8153, 6), 18, 0x14138e0821c48829a141124⟩,
  ⟨(15888, 8153, 7), 18, 0x1623812d1202482c8682824⟩,
  ⟨(15888, 8153, 9), 18, 0x8d2a80a12a023102b2b4e5⟩,
  ⟨(15932, 8132, 0), 18, 0xc580d0d010e4691a60ae0b⟩,
  ⟨(15932, 8132, 3), 18, 0x1c2801c0240e4824866ac30⟩,
  ⟨(15932, 8132, 7), 18, 0x870416122004684e081c4a⟩,
  ⟨(15932, 8132, 10), 18, 0x1c2801c0240e48248b09830⟩,
]

private theorem anPrefixRepairWords14_checked :
    anPrefixRepairWords14.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords15 : List CosetSolutionWord := [
  ⟨(16080, 28793, 0), 18, 0x14450dab228075b4e4584c1⟩,
  ⟨(16080, 28793, 1), 18, 0xe4389a82286882e086a089⟩,
  ⟨(16080, 28793, 2), 18, 0xaa2c161218ad11c4709e02⟩,
  ⟨(16080, 28793, 3), 18, 0x14450dab22808534e1404c1⟩,
  ⟨(16460, 28652, 0), 18, 0x45595a358e06219a90988b⟩,
  ⟨(16460, 28652, 1), 18, 0x45595a358e0622c29819a6⟩,
  ⟨(16460, 28652, 4), 18, 0x45595a358e06219a90ada6⟩,
  ⟨(16460, 28652, 5), 18, 0xf029824581a1509a4380ed⟩,
  ⟨(16687, 21270, 3), 18, 0x72400a010eb0b50d2402b⟩,
  ⟨(16696, 21271, 3), 18, 0xd0a8b01850a0b56d24028⟩,
  ⟨(17352, 22699, 3), 18, 0x43304e5825a7690d0240e1⟩,
  ⟨(17352, 22699, 5), 18, 0x4341143698303860981204⟩,
  ⟨(17352, 22699, 8), 18, 0xe1584880360381c102280a⟩,
  ⟨(17352, 26187, 0), 18, 0x558545819a78052d5120a⟩,
  ⟨(17540, 9524, 0), 18, 0xe15160b2280b81da134164⟩,
  ⟨(17540, 9524, 6), 18, 0x8d19c4701e00490281b543⟩,
]

private theorem anPrefixRepairWords15_checked :
    anPrefixRepairWords15.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWordsPart1 : List CosetSolutionWord :=
  anPrefixRepairWords8 ++
  anPrefixRepairWords9 ++
  anPrefixRepairWords10 ++
  anPrefixRepairWords11 ++
  anPrefixRepairWords12 ++
  anPrefixRepairWords13 ++
  anPrefixRepairWords14 ++
  anPrefixRepairWords15

theorem anPrefixRepairWordsPart1_checked : anPrefixRepairWordsPart1.all (CosetSolutionWord.check [13, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, anPrefixRepairWordsPart1,
    anPrefixRepairWords8_checked,
    anPrefixRepairWords9_checked,
    anPrefixRepairWords10_checked,
    anPrefixRepairWords11_checked,
    anPrefixRepairWords12_checked,
    anPrefixRepairWords13_checked,
    anPrefixRepairWords14_checked,
    anPrefixRepairWords15_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
