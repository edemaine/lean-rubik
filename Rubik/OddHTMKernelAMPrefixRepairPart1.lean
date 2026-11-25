module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for repair positions in the AM coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def amPrefixRepairWords8 : List CosetSolutionWord := [
  ⟨(10936, 34056, 11), 18, 0x14c218282394c0354d0c16d⟩,
  ⟨(11268, 9723, 4), 18, 0xb13bc6c03430404ed0a42b⟩,
  ⟨(11279, 33874, 9), 18, 0x4d2340c02a0609886691b0⟩,
  ⟨(11308, 39633, 6), 17, 0x6134a9614e16a42924104⟩,
  ⟨(11308, 39633, 7), 18, 0x1a2801c0240e482486699a1⟩,
  ⟨(11313, 9004, 1), 18, 0xf0441a622c6d12d8580524⟩,
  ⟨(11313, 9004, 5), 18, 0x1c550d4440121309b04854d⟩,
  ⟨(11524, 36582, 8), 18, 0x1a903c0788961708c4829a9⟩,
  ⟨(11524, 37206, 1), 18, 0x1a2801c0811645b4866a9a1⟩,
  ⟨(11529, 13783, 7), 18, 0x1c2691425092d0a15033601⟩,
  ⟨(11529, 19303, 11), 18, 0x10134500380d4b50d0a427⟩,
  ⟨(11531, 7608, 11), 17, 0x8098269141334d0311a7⟩,
  ⟨(11531, 9343, 2), 18, 0x1a2801c23b428811614c14d⟩,
  ⟨(11531, 9343, 7), 18, 0x1a2801c254088685644b4ed⟩,
  ⟨(11531, 14358, 0), 18, 0x1a2801c0684f00ac860ac27⟩,
  ⟨(11531, 22489, 8), 18, 0x1a2801c0690e14b530491aa⟩,
]

private theorem amPrefixRepairWords8_checked :
    amPrefixRepairWords8.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords9 : List CosetSolutionWord := [
  ⟨(11531, 37399, 0), 17, 0x80982685500a0890a02a⟩,
  ⟨(11531, 39798, 1), 17, 0x809805342b81101340ed⟩,
  ⟨(11531, 39798, 10), 17, 0x809803c08b685043354d⟩,
  ⟨(11532, 14478, 10), 18, 0x1c0690e0380cd09d704b601⟩,
  ⟨(11532, 20118, 8), 18, 0x10130aa014d0584896a026⟩,
  ⟨(11535, 9918, 0), 18, 0x6f511c5889700a86a6a8ad⟩,
  ⟨(11535, 12631, 0), 18, 0x1c468608224e0410e259c06⟩,
  ⟨(11535, 21894, 0), 18, 0x1304912169026629a172d82⟩,
  ⟨(11535, 34063, 0), 18, 0x4d2340c01887684cd21941⟩,
  ⟨(11543, 31639, 11), 18, 0x4d2246c2a9a1226080a609⟩,
  ⟨(11543, 32287, 2), 17, 0x809806a0280c0c121c87⟩,
  ⟨(11551, 35661, 7), 18, 0x1113402c5c40b091613b4e4⟩,
  ⟨(11632, 30616, 2), 18, 0x1c0400e481a070285012c87⟩,
  ⟨(11632, 30616, 3), 18, 0xce4920a2392e2822b8a4a7⟩,
  ⟨(11887, 4389, 3), 18, 0x1c91c0ab689b0099a86a5b0⟩,
  ⟨(11887, 4389, 10), 18, 0x6a229a0615a46c0d058564⟩,
]

private theorem amPrefixRepairWords9_checked :
    amPrefixRepairWords9.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords10 : List CosetSolutionWord := [
  ⟨(12016, 3664, 1), 18, 0x1a2801c0534c131161405a6⟩,
  ⟨(12312, 3697, 0), 18, 0x140828a138cf0585cb1c188⟩,
  ⟨(12989, 21297, 4), 18, 0x1a2801c2312012260a09206⟩,
  ⟨(12989, 21297, 7), 18, 0x1a2801c231201220876c02b⟩,
  ⟨(12989, 21300, 2), 18, 0x1c70c0e0385a05c1a622504⟩,
  ⟨(12989, 21300, 11), 18, 0x1c70c143505a2410286a88d⟩,
  ⟨(12989, 21987, 1), 18, 0x1ca0c142505a2441a922cc4⟩,
  ⟨(12989, 21987, 8), 18, 0x1ca0c0e5385a05902b69c8d⟩,
  ⟨(12989, 21998, 5), 17, 0x809805b424391ab6c026⟩,
  ⟨(12989, 21998, 10), 17, 0x80980311b0534266c026⟩,
  ⟨(13024, 20776, 10), 18, 0x1310c0315b04b0b54d0c027⟩,
  ⟨(13070, 8530, 2), 18, 0x1e188202608878182682c27⟩,
  ⟨(13070, 8530, 7), 18, 0x1a0440ed0986f1c02822428⟩,
  ⟨(13075, 30398, 5), 18, 0x2e544f11c0243410d410e4⟩,
  ⟨(13075, 30398, 8), 18, 0x1ca2286d59140341414b4cd⟩,
  ⟨(13075, 30398, 9), 18, 0x1017818b0c521685a622828⟩,
]

private theorem amPrefixRepairWords10_checked :
    amPrefixRepairWords10.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords11 : List CosetSolutionWord := [
  ⟨(13199, 2340, 5), 18, 0x1a2801c2311ab6a824590e1⟩,
  ⟨(13199, 15084, 2), 18, 0x1c62c0665406b2242d42887⟩,
  ⟨(13548, 35536, 3), 18, 0x4e7889013890505018220e⟩,
  ⟨(13548, 35536, 7), 18, 0xee544912b4c4698890aa01⟩,
  ⟨(13707, 35447, 1), 18, 0xee544912c0245912d410e4⟩,
  ⟨(13707, 35447, 10), 18, 0xcc1258561521391a60ac8d⟩,
  ⟨(13714, 8409, 4), 18, 0x10334ac2a4876910140501⟩,
  ⟨(13714, 8409, 6), 18, 0x10334ac2a1a70b51048501⟩,
  ⟨(13714, 8409, 11), 18, 0x1c721cad410e24c0e13352d⟩,
  ⟨(13759, 20661, 1), 18, 0x10130b000e0622db022430⟩,
  ⟨(13759, 20661, 3), 18, 0x8e315304c4c0780b0325aa⟩,
  ⟨(13798, 21298, 1), 18, 0x1c802846688896ada14c08a⟩,
  ⟨(13798, 21298, 2), 18, 0x1c802846688896988d4408a⟩,
  ⟨(13798, 21298, 5), 18, 0x1c1501a481c096c121511aa⟩,
  ⟨(13798, 21298, 9), 18, 0x1c80284668888099a14c08a⟩,
  ⟨(13798, 21298, 10), 18, 0x60b4ac185a68242624170⟩,
]

private theorem amPrefixRepairWords11_checked :
    amPrefixRepairWords11.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords12 : List CosetSolutionWord := [
  ⟨(13798, 21307, 1), 18, 0x1c70c143505a23102b22504⟩,
  ⟨(13798, 21307, 5), 17, 0xe128b00a603501a0819ab⟩,
  ⟨(13798, 21307, 8), 18, 0x6a229a060e090c09033428⟩,
  ⟨(13798, 21988, 2), 18, 0x1ca0c0e5385a04902822cc4⟩,
  ⟨(13798, 21988, 4), 17, 0xe01c7009a05389a2825a8⟩,
  ⟨(13798, 21988, 11), 18, 0x1c1389a71894d0220d434e4⟩,
  ⟨(13798, 22007, 1), 18, 0x1cb11c09680866a48d5c087⟩,
  ⟨(13798, 22007, 2), 18, 0x1cb11c09680866a1a134087⟩,
  ⟨(13798, 22007, 4), 18, 0x1c1389a4828466c0c1391a7⟩,
  ⟨(13798, 22007, 6), 18, 0x1cb11c096808b0a5a134087⟩,
  ⟨(13798, 22007, 7), 18, 0x1c1389a4828466c0c15060a⟩,
  ⟨(13828, 14275, 1), 17, 0x80982220903ae0b21c30⟩,
  ⟨(14073, 30501, 5), 17, 0x809803b4c15920169d61⟩,
  ⟨(14468, 4392, 0), 18, 0x1c602846540a60c0c4691ab⟩,
  ⟨(15432, 2715, 0), 18, 0x2f2442c11e082182482430⟩,
  ⟨(15432, 2715, 1), 18, 0x2f2442c11e09819b00a030⟩,
]

private theorem amPrefixRepairWords12_checked :
    amPrefixRepairWords12.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords13 : List CosetSolutionWord := [
  ⟨(15432, 2715, 7), 18, 0x1113402c5c4066c16d50550⟩,
  ⟨(15452, 26394, 0), 18, 0x22809da60b48e43cee5b046⟩,
  ⟨(15452, 36903, 9), 17, 0x8098221da6819a16856d⟩,
  ⟨(15768, 31870, 9), 18, 0x4d4c06c1856d410c482430⟩,
  ⟨(15842, 4800, 4), 18, 0x1c02a1b05b46d0b4e53c02d⟩,
  ⟨(15842, 4800, 9), 18, 0x1c02ac24340700c1405348d⟩,
  ⟨(15842, 4800, 11), 18, 0x1c02a4243340d0b4e38120a⟩,
  ⟨(15842, 14977, 0), 18, 0x903c4ef540315116802500⟩,
  ⟨(15842, 14977, 8), 18, 0x1cb11c096808b0a5a1591a7⟩,
  ⟨(15842, 14977, 11), 18, 0x1ca09c700a8476ae0d410ed⟩,
  ⟨(15842, 30337, 5), 18, 0x1c21adb0434ad0b5435402d⟩,
  ⟨(15842, 30337, 6), 18, 0x1c21a0244c0b00c0e23b48d⟩,
  ⟨(15842, 30337, 8), 18, 0x1c2198244b44d0b54581207⟩,
  ⟨(15842, 32256, 0), 18, 0xed230910c14e3916812cc2⟩,
  ⟨(15842, 32256, 8), 18, 0x1c7234e50a89012c81304ed⟩,
  ⟨(15842, 32256, 11), 18, 0x1c80284668888099a1411aa⟩,
]

private theorem amPrefixRepairWords13_checked :
    amPrefixRepairWords13.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords14 : List CosetSolutionWord := [
  ⟨(15858, 4201, 8), 18, 0x1a2801c04c10d4c16168486⟩,
  ⟨(15858, 14352, 0), 18, 0x1c21adb0334aa09e00510ed⟩,
  ⟨(15858, 14352, 8), 17, 0x809804348d818876c089⟩,
  ⟨(15858, 14352, 11), 18, 0x1ca0a80d21c0a82e0d4054d⟩,
  ⟨(15858, 35352, 11), 17, 0x809823416d3410168489⟩,
  ⟨(15858, 37393, 0), 18, 0x1c02a1b04b4670aa023914d⟩,
  ⟨(15858, 37393, 8), 18, 0x1c15160151daa02481404ed⟩,
  ⟨(15858, 37393, 11), 18, 0x1a2801c25b48d8248a6c086⟩,
  ⟨(15888, 8153, 0), 18, 0x4d2340c01dab6ac8b0b424⟩,
  ⟨(15888, 8153, 6), 18, 0x204609c3394d0490c16a88f⟩,
  ⟨(15888, 8153, 7), 18, 0x180688e180d21220876814d⟩,
  ⟨(15888, 8153, 9), 18, 0x4d2340c02a060ada60b424⟩,
  ⟨(15932, 8132, 0), 17, 0x6134a961561411ab6854d⟩,
  ⟨(15932, 8132, 3), 18, 0x1a2801c0240e4824866ac30⟩,
  ⟨(15932, 8132, 7), 18, 0xc26952c299a6534266854d⟩,
  ⟨(15932, 8132, 10), 18, 0x1a2801c0240e48248b09830⟩,
]

private theorem amPrefixRepairWords14_checked :
    amPrefixRepairWords14.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords15 : List CosetSolutionWord := [
  ⟨(16080, 28793, 0), 18, 0xe3b41133c076058a0c090⟩,
  ⟨(16080, 28793, 1), 18, 0x2e544f11c02459101434ed⟩,
  ⟨(16080, 28793, 2), 18, 0x1017818b0c521685a621c89⟩,
  ⟨(16080, 28793, 3), 18, 0x1c438da23360b810ed29caa⟩,
  ⟨(16460, 28652, 0), 18, 0xcc125856152150606219a1⟩,
  ⟨(16460, 28652, 1), 18, 0xcc12585615103b42682da1⟩,
  ⟨(16460, 28652, 4), 18, 0xcc12585615103b42b219a1⟩,
  ⟨(16460, 28652, 5), 18, 0xee544912c0245912d4c14d⟩,
  ⟨(16687, 21270, 3), 18, 0x1c3440ca681a14408759006⟩,
  ⟨(16696, 21271, 3), 18, 0x60b5704958581830385a6⟩,
  ⟨(17352, 22699, 3), 18, 0x1c84b56d82c471354d028a7⟩,
  ⟨(17352, 22699, 5), 18, 0xcc38989711a1410c4334e1⟩,
  ⟨(17352, 22699, 8), 18, 0xcc38989711a14c164334e1⟩,
  ⟨(17352, 26187, 0), 17, 0x8098222c8922c866a48d⟩,
  ⟨(17540, 9524, 0), 18, 0x2c5c4487ada13b60822e01⟩,
  ⟨(17540, 9524, 6), 18, 0x2e544f12b42431110434f0⟩,
]

private theorem amPrefixRepairWords15_checked :
    amPrefixRepairWords15.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWordsPart1 : List CosetSolutionWord :=
  amPrefixRepairWords8 ++
  amPrefixRepairWords9 ++
  amPrefixRepairWords10 ++
  amPrefixRepairWords11 ++
  amPrefixRepairWords12 ++
  amPrefixRepairWords13 ++
  amPrefixRepairWords14 ++
  amPrefixRepairWords15

theorem amPrefixRepairWordsPart1_checked : amPrefixRepairWordsPart1.all (CosetSolutionWord.check [14, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, amPrefixRepairWordsPart1,
    amPrefixRepairWords8_checked,
    amPrefixRepairWords9_checked,
    amPrefixRepairWords10_checked,
    amPrefixRepairWords11_checked,
    amPrefixRepairWords12_checked,
    amPrefixRepairWords13_checked,
    amPrefixRepairWords14_checked,
    amPrefixRepairWords15_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
