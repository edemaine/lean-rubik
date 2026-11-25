module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for repair positions in the AH coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def ahPrefixRepairWords8 : List CosetSolutionWord := [
  ⟨(10936, 34056, 11), 18, 0x10351502491a822e0b0c12d⟩,
  ⟨(11268, 9723, 4), 18, 0xc0688c081c8d504d031161⟩,
  ⟨(11279, 33874, 9), 18, 0x2a0a04d2a468805016982d⟩,
  ⟨(11308, 39633, 6), 18, 0x103381034056d220903410d⟩,
  ⟨(11308, 39633, 7), 18, 0x88505426a60b0c0ed30510⟩,
  ⟨(11313, 9004, 1), 18, 0x102228900200b24030484cd⟩,
  ⟨(11313, 9004, 5), 18, 0x10351502485705360669141⟩,
  ⟨(11524, 36582, 8), 18, 0xc5388c50ada9219a45b56d⟩,
  ⟨(11524, 37206, 1), 18, 0x2038114254006091a149124⟩,
  ⟨(11529, 13783, 7), 18, 0x1a569140534480920159164⟩,
  ⟨(11529, 19303, 11), 18, 0x103381030a60b222044c130⟩,
  ⟨(11531, 7608, 11), 18, 0xc080d650b4868260921c90⟩,
  ⟨(11531, 9343, 2), 18, 0xc0688c05050d0c02b0a090⟩,
  ⟨(11531, 9343, 7), 18, 0x2b015a56988a82488805a9⟩,
  ⟨(11531, 14358, 0), 18, 0xc550cc2390ed5c16d58544⟩,
  ⟨(11531, 22489, 8), 18, 0x102695230c0886adab21c8d⟩,
]

private theorem ahPrefixRepairWords8_checked :
    ahPrefixRepairWords8.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords9 : List CosetSolutionWord := [
  ⟨(11531, 37399, 0), 18, 0x10351500390f04b53048544⟩,
  ⟨(11531, 39798, 1), 18, 0x2910e0381a0a0a20b6860b⟩,
  ⟨(11531, 39798, 10), 18, 0xc0688c0384cd09c8d5c161⟩,
  ⟨(11532, 14478, 10), 18, 0x1b0580e258d2469d6181208⟩,
  ⟨(11532, 20118, 8), 18, 0x24581a330d2d8056d38486⟩,
  ⟨(11535, 9918, 0), 18, 0xc0688c0540866988624027⟩,
  ⟨(11535, 12631, 0), 17, 0x1584e26a5ab24088684cd⟩,
  ⟨(11535, 21894, 0), 17, 0x1484e082e092348680510⟩,
  ⟨(11535, 34063, 0), 18, 0x1026952509829690c438601⟩,
  ⟨(11543, 31639, 11), 18, 0x2448a054156d8053038488⟩,
  ⟨(11543, 32287, 2), 18, 0x1b0488e04956481d21691a6⟩,
  ⟨(11551, 35661, 7), 17, 0x440a0469ca74854369104⟩,
  ⟨(11632, 30616, 2), 18, 0x10280102805ab69c87225ab⟩,
  ⟨(11632, 30616, 3), 18, 0x10280102805a7590ed225ab⟩,
  ⟨(11887, 4389, 3), 18, 0xc0688c0686066a830334eb⟩,
  ⟨(11887, 4389, 10), 18, 0xc0688c06860981c8722e09⟩,
]

private theorem ahPrefixRepairWords9_checked :
    ahPrefixRepairWords9.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords10 : List CosetSolutionWord := [
  ⟨(12016, 3664, 1), 17, 0x4301a481c6758545810c4⟩,
  ⟨(12312, 3697, 0), 18, 0xc080d630b6066ac860a9b0⟩,
  ⟨(12989, 21297, 4), 18, 0xc080d630a606805a1404ed⟩,
  ⟨(12989, 21297, 7), 18, 0xc5388c3810ed591a923510⟩,
  ⟨(12989, 21300, 2), 18, 0xc080d63804d04920b0c150⟩,
  ⟨(12989, 21300, 11), 18, 0x27591402242433510504c1⟩,
  ⟨(12989, 21987, 1), 18, 0x102695230b4e43412d0a207⟩,
  ⟨(12989, 21987, 8), 18, 0xc550cc041204824304c0e4⟩,
  ⟨(12989, 21998, 5), 18, 0x27484e2825a66c10a6ac30⟩,
  ⟨(12989, 21998, 10), 18, 0x102695250ada8686013054d⟩,
  ⟨(13024, 20776, 10), 18, 0x1035150232e04821a822204⟩,
  ⟨(13070, 8530, 2), 18, 0x274914082486690e45c110⟩,
  ⟨(13070, 8530, 7), 18, 0x2749140821ab804e131130⟩,
  ⟨(13075, 30398, 5), 18, 0xc5388c55c10d098304856d⟩,
  ⟨(13075, 30398, 8), 18, 0xc5388c530504699a14056d⟩,
  ⟨(13075, 30398, 9), 18, 0x8650540818880b54d410d0⟩,
]

private theorem ahPrefixRepairWords10_checked :
    ahPrefixRepairWords10.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords11 : List CosetSolutionWord := [
  ⟨(13199, 2340, 5), 18, 0xc0688c221a04384f0310cd⟩,
  ⟨(13199, 15084, 2), 18, 0x103381035848d090ca219a1⟩,
  ⟨(13548, 35536, 3), 18, 0x10351502424888242481830⟩,
  ⟨(13548, 35536, 7), 18, 0x103515023b5043adb00ac30⟩,
  ⟨(13707, 35447, 1), 18, 0x10269525099b03c0d00a5b0⟩,
  ⟨(13707, 35447, 10), 18, 0xc0688c24342822da881124⟩,
  ⟨(13714, 8409, 4), 18, 0x10338103334f03ada481121⟩,
  ⟨(13714, 8409, 6), 18, 0x10338103440c169daa0c0c1⟩,
  ⟨(13714, 8409, 11), 18, 0x103381033354d328900c101⟩,
  ⟨(13759, 20661, 1), 18, 0x2910e036a5a8804e141161⟩,
  ⟨(13759, 20661, 3), 18, 0x88505408220b2282d33564⟩,
  ⟨(13798, 21298, 1), 18, 0x1035150044029222082288b⟩,
  ⟨(13798, 21298, 2), 18, 0xc080d653913009124685a8⟩,
  ⟨(13798, 21298, 5), 18, 0xc080d65405a9221a43c090⟩,
  ⟨(13798, 21298, 9), 18, 0x10351500440292242881da6⟩,
  ⟨(13798, 21298, 10), 18, 0xc0688c2391300a82482029⟩,
]

private theorem ahPrefixRepairWords11_checked :
    ahPrefixRepairWords11.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords12 : List CosetSolutionWord := [
  ⟨(13798, 21307, 1), 18, 0x275914222424585043b561⟩,
  ⟨(13798, 21307, 5), 18, 0xc080d65405a9221a43b42d⟩,
  ⟨(13798, 21307, 8), 18, 0x27591422242433510504c1⟩,
  ⟨(13798, 21988, 2), 18, 0x102695235c08b6ada13b48d⟩,
  ⟨(13798, 21988, 4), 18, 0x2749140219b040521534c4⟩,
  ⟨(13798, 21988, 11), 18, 0x27591406ae086c0cd54164⟩,
  ⟨(13798, 22007, 1), 18, 0x27484e081d703360b09830⟩,
  ⟨(13798, 22007, 2), 18, 0x102695235c08b6ada13c030⟩,
  ⟨(13798, 22007, 4), 18, 0xc550cc23342b219a621c29⟩,
  ⟨(13798, 22007, 6), 18, 0xc550cc23342b22c266a9a8⟩,
  ⟨(13798, 22007, 7), 18, 0xc550cc23342b219ab6a9a8⟩,
  ⟨(13828, 14275, 1), 18, 0x88505406a5a80988669826⟩,
  ⟨(14073, 30501, 5), 18, 0xc0688c2811215c14d0c0cd⟩,
  ⟨(14468, 4392, 0), 18, 0xc080d630b60b0988869c2a⟩,
  ⟨(15432, 2715, 0), 18, 0x27591408182909c9041110⟩,
  ⟨(15432, 2715, 1), 18, 0x46234ed41150415a33b550⟩,
]

private theorem ahPrefixRepairWords12_checked :
    ahPrefixRepairWords12.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords13 : List CosetSolutionWord := [
  ⟨(15432, 2715, 7), 18, 0x27591408182881da449110⟩,
  ⟨(15452, 26394, 0), 18, 0xc0688c2690e4411a6825a4⟩,
  ⟨(15452, 36903, 9), 18, 0xc550cc032c8b098246a5a4⟩,
  ⟨(15768, 31870, 9), 18, 0x1028010068550304c46a424⟩,
  ⟨(15842, 4800, 4), 18, 0xc080d654b4882242d385a4⟩,
  ⟨(15842, 4800, 9), 18, 0x2759142224243356d50510⟩,
  ⟨(15842, 4800, 11), 18, 0x2759142221b03056154130⟩,
  ⟨(15842, 14977, 0), 18, 0xc550cc25860b6ae060a828⟩,
  ⟨(15842, 14977, 8), 18, 0xc550cc2334268188682a09⟩,
  ⟨(15842, 14977, 11), 18, 0xc550cc2334268188b21c28⟩,
  ⟨(15842, 30337, 5), 18, 0x27591406ae086c0cd3b4cd⟩,
  ⟨(15842, 30337, 6), 18, 0x102695235c08622c3038604⟩,
  ⟨(15842, 30337, 8), 18, 0x2749140219b0405215356d⟩,
  ⟨(15842, 32256, 0), 18, 0xc0688c25050169db022209⟩,
  ⟨(15842, 32256, 8), 18, 0x10351500440286a08921c26⟩,
  ⟨(15842, 32256, 11), 18, 0xc0688c23913009c246a609⟩,
]

private theorem ahPrefixRepairWords13_checked :
    ahPrefixRepairWords13.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords14 : List CosetSolutionWord := [
  ⟨(15858, 4201, 8), 18, 0xc080d650c0e44916169887⟩,
  ⟨(15858, 14352, 0), 18, 0x103381056914d440260b564⟩,
  ⟨(15858, 14352, 8), 18, 0x10269525098882342d334e1⟩,
  ⟨(15858, 14352, 11), 18, 0x900288a80d503a60d410ed⟩,
  ⟨(15858, 35352, 11), 18, 0x102695230b4e45912182087⟩,
  ⟨(15858, 37393, 0), 18, 0xc5388c381150334280c124⟩,
  ⟨(15858, 37393, 8), 18, 0x20169550691a23ac81404ed⟩,
  ⟨(15858, 37393, 11), 18, 0xc080d630a08624030440e1⟩,
  ⟨(15888, 8153, 0), 18, 0xc5388c533530434886c0c4⟩,
  ⟨(15888, 8153, 6), 18, 0xc080d6309a0a6c1646ac24⟩,
  ⟨(15888, 8153, 7), 18, 0xc080d6309a076c0cd09824⟩,
  ⟨(15888, 8153, 9), 18, 0xc5388c5585246a1a16a606⟩,
  ⟨(15932, 8132, 0), 18, 0x88505426a6066854134104⟩,
  ⟨(15932, 8132, 3), 18, 0x1a25916d31570405a45056d⟩,
  ⟨(15932, 8132, 7), 18, 0x88505426a0860c15031124⟩,
  ⟨(15932, 8132, 10), 17, 0x268d012242a688e2394e3⟩,
]

private theorem ahPrefixRepairWords14_checked :
    ahPrefixRepairWords14.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords15 : List CosetSolutionWord := [
  ⟨(16080, 28793, 0), 18, 0x865054082da880541434c4⟩,
  ⟨(16080, 28793, 1), 18, 0x8650540818880b54d41164⟩,
  ⟨(16080, 28793, 2), 17, 0x814c122c2a800e038ce5⟩,
  ⟨(16080, 28793, 3), 18, 0x2004913040d2d3060450530⟩,
  ⟨(16460, 28652, 0), 18, 0x103381034416d340866c104⟩,
  ⟨(16460, 28652, 1), 18, 0x102695250a1a76c1100a024⟩,
  ⟨(16460, 28652, 4), 18, 0x102695250a1aa6c12482424⟩,
  ⟨(16460, 28652, 5), 18, 0xc0688c23342b2208b0c16d⟩,
  ⟨(16687, 21270, 3), 18, 0x102695250b607591014c0e4⟩,
  ⟨(16696, 21271, 3), 18, 0x10280102685245b6090ac29⟩,
  ⟨(17352, 22699, 3), 18, 0x275914030604335613b564⟩,
  ⟨(17352, 22699, 5), 18, 0xc0688c0819a44912433426⟩,
  ⟨(17352, 22699, 8), 18, 0xc550cc06850d4412482606⟩,
  ⟨(17352, 26187, 0), 18, 0xc080d65440e16c0296c089⟩,
  ⟨(17540, 9524, 0), 18, 0x275914269a09684e14c164⟩,
  ⟨(17540, 9524, 6), 18, 0x2910e05822066a82968564⟩,
]

private theorem ahPrefixRepairWords15_checked :
    ahPrefixRepairWords15.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWordsPart1 : List CosetSolutionWord :=
  ahPrefixRepairWords8 ++
  ahPrefixRepairWords9 ++
  ahPrefixRepairWords10 ++
  ahPrefixRepairWords11 ++
  ahPrefixRepairWords12 ++
  ahPrefixRepairWords13 ++
  ahPrefixRepairWords14 ++
  ahPrefixRepairWords15

theorem ahPrefixRepairWordsPart1_checked : ahPrefixRepairWordsPart1.all (CosetSolutionWord.check [7, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, ahPrefixRepairWordsPart1,
    ahPrefixRepairWords8_checked,
    ahPrefixRepairWords9_checked,
    ahPrefixRepairWords10_checked,
    ahPrefixRepairWords11_checked,
    ahPrefixRepairWords12_checked,
    ahPrefixRepairWords13_checked,
    ahPrefixRepairWords14_checked,
    ahPrefixRepairWords15_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
