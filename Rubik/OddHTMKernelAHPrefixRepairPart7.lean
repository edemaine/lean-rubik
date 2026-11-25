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

def ahPrefixRepairWords56 : List CosetSolutionWord := [
  ⟨(36479, 849, 4), 17, 0x1584e280510491614b4ed⟩,
  ⟨(36479, 849, 7), 17, 0x1584e280510435704414d⟩,
  ⟨(36479, 849, 11), 17, 0x1584e2805214c0c44c14d⟩,
  ⟨(36479, 6503, 0), 18, 0x27491404914d0b42b6a026⟩,
  ⟨(37094, 28161, 1), 18, 0x275914269a09684e14116d⟩,
  ⟨(37094, 28161, 10), 18, 0x27591426ac88810e44b4cd⟩,
  ⟨(37099, 4607, 5), 18, 0x88505426a0860c1503110d⟩,
  ⟨(37099, 4607, 9), 18, 0x103381034b4d00a02d58530⟩,
  ⟨(37099, 4607, 11), 18, 0x10338103404c48220130530⟩,
  ⟨(37127, 3645, 1), 18, 0xc550cc032c8b098246a02d⟩,
  ⟨(37127, 3645, 3), 18, 0xc550cc032c866ac246a02d⟩,
  ⟨(37140, 20587, 9), 18, 0x10280100221a4384ed41110⟩,
  ⟨(37140, 32371, 10), 18, 0xc5388c5484900910a22201⟩,
  ⟨(37208, 12532, 7), 18, 0xc080d650c0e443570099a7⟩,
  ⟨(37208, 12532, 11), 18, 0xc080d6380564405ab2354d⟩,
  ⟨(37208, 12551, 2), 18, 0xc080d630a606805a140550⟩,
]

private theorem ahPrefixRepairWords56_checked :
    ahPrefixRepairWords56.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords57 : List CosetSolutionWord := [
  ⟨(37208, 12551, 9), 18, 0x27584e06ae06536088242d⟩,
  ⟨(37208, 17458, 1), 18, 0x10338105690f04920b240cd⟩,
  ⟨(37208, 17458, 6), 18, 0x102695250ada868601304f0⟩,
  ⟨(37208, 17467, 8), 18, 0x27591426ae090916d3b561⟩,
  ⟨(37208, 17467, 10), 18, 0x102695256850d591a90b54d⟩,
  ⟨(37327, 2253, 2), 18, 0xc550cc0425a469a06219a4⟩,
  ⟨(37884, 722, 2), 18, 0x104305646a827041436ae0a⟩,
  ⟨(37884, 722, 10), 18, 0x1009c6b0a8ad5416d0ae01⟩,
  ⟨(37884, 8872, 1), 18, 0x1009c10019a90adaa234ed⟩,
  ⟨(37884, 8872, 8), 18, 0x1009c1002c2822daa0b550⟩,
  ⟨(37884, 8872, 9), 18, 0x47234671c1413049022dab⟩,
  ⟨(37884, 8872, 11), 18, 0x1009c10019a8819a70c14d⟩,
  ⟨(37884, 14492, 8), 18, 0xc5388c50988982da4310d0⟩,
  ⟨(37884, 20132, 0), 18, 0x203804e402a02441a1819ab⟩,
  ⟨(37884, 20132, 8), 18, 0x43854d2a8680c13023426⟩,
  ⟨(37895, 5887, 3), 18, 0x70b40d0117051206804c4⟩,
]

private theorem ahPrefixRepairWords57_checked :
    ahPrefixRepairWords57.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords58 : List CosetSolutionWord := [
  ⟨(38340, 25415, 2), 18, 0x103381033a4870a20168524⟩,
  ⟨(38340, 25415, 5), 18, 0x10338103584cb6a02d23504⟩,
  ⟨(38351, 2868, 6), 18, 0x10269525692046a20854029⟩,
  ⟨(38351, 2868, 10), 18, 0x10269525692046a206690eb⟩,
  ⟨(38666, 2541, 5), 18, 0x27584e06a02782c290b429⟩,
  ⟨(38666, 2541, 6), 18, 0x27584e069a070a1a9691a8⟩,
  ⟨(38666, 2541, 8), 17, 0xf5062a3bda13b02928202⟩,
  ⟨(38666, 2541, 11), 17, 0xe09d8a3c1ca0c42b28200⟩,
  ⟨(38666, 4817, 0), 18, 0x1035150081c266a5b02188a⟩,
  ⟨(38666, 4817, 1), 18, 0x275914280489699b059170⟩,
  ⟨(38666, 4817, 2), 18, 0xc0688c03856182a04584c4⟩,
  ⟨(38666, 4817, 3), 18, 0x102801025056d22086811a4⟩,
  ⟨(38666, 4817, 4), 18, 0xc0688c0384cd09c8d304c4⟩,
  ⟨(38666, 4817, 5), 18, 0xc0688c03856182a0433564⟩,
  ⟨(38666, 4817, 6), 18, 0x103515008288b2242482c8a⟩,
  ⟨(38666, 4817, 7), 18, 0xc0688c051161829a1584c4⟩,
]

private theorem ahPrefixRepairWords58_checked :
    ahPrefixRepairWords58.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords59 : List CosetSolutionWord := [
  ⟨(38666, 4817, 8), 18, 0x2759142234cd4349031170⟩,
  ⟨(38666, 4817, 9), 18, 0x1035150081c266a0246ac27⟩,
  ⟨(38666, 4817, 10), 18, 0xc0688c0384cd0a8305b564⟩,
  ⟨(38666, 4817, 11), 18, 0x275914223561405a4334d0⟩,
  ⟨(38666, 19937, 0), 18, 0x1028010080521585a6829a1⟩,
  ⟨(38666, 19937, 3), 18, 0x10351500390f04b530484e1⟩,
  ⟨(38666, 20224, 4), 18, 0x27484e28182a8248681206⟩,
  ⟨(38666, 20224, 8), 17, 0x1109dea3c5aa0b829189a2⟩,
  ⟨(38666, 20224, 9), 18, 0x27484e2818276a42b0c02b⟩,
  ⟨(38666, 20224, 11), 17, 0xc5060c51dc13bc2b189a0⟩,
  ⟨(38666, 30356, 0), 18, 0xc550cc269c2882db02208a⟩,
  ⟨(38666, 30356, 1), 18, 0x10280102511216aa0148504⟩,
  ⟨(38666, 30356, 2), 18, 0xc0688c03b42b22c88805a4⟩,
  ⟨(38666, 30356, 3), 18, 0xc0688c050524685a62202d⟩,
  ⟨(38666, 30356, 4), 18, 0xc550cc26a88922c246a48a⟩,
  ⟨(38666, 30356, 5), 18, 0xc550cc269c288182482427⟩,
]

private theorem ahPrefixRepairWords59_checked :
    ahPrefixRepairWords59.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords60 : List CosetSolutionWord := [
  ⟨(38666, 30356, 6), 18, 0x102801023850d2282d40504⟩,
  ⟨(38666, 30356, 7), 18, 0x27491406848b821b04912d⟩,
  ⟨(38666, 30356, 8), 18, 0x27491406848b824244c10d⟩,
  ⟨(38666, 30356, 9), 18, 0xc0688c050524685ab6a42d⟩,
  ⟨(38666, 30356, 10), 18, 0xc0688c05050d0c0266a42d⟩,
  ⟨(38666, 30356, 11), 18, 0x2749140684860a0244112d⟩,
  ⟨(38666, 31076, 0), 18, 0xc0688c268561486086aa01⟩,
  ⟨(38666, 31076, 3), 18, 0xc550cc2390ed5c16d584e1⟩,
  ⟨(38682, 2537, 11), 17, 0xe0b88a2448153828281a0⟩,
  ⟨(38682, 3137, 11), 17, 0xc0aa2a3bda70bc2928202⟩,
  ⟨(38682, 4816, 3), 18, 0x18580dc7011644056182a04⟩,
  ⟨(38682, 4816, 8), 18, 0xc550cc26848a2220b0ac87⟩,
  ⟨(38682, 4821, 11), 18, 0xc5388c56c0e13360722206⟩,
  ⟨(38682, 20228, 8), 17, 0xf0a981505e13bc2618a02⟩,
  ⟨(38682, 25244, 8), 17, 0xf51c2c2288f3bc2818a02⟩,
  ⟨(38682, 30352, 8), 18, 0x103381036c0e143607219a8⟩,
]

private theorem ahPrefixRepairWords60_checked :
    ahPrefixRepairWords60.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords61 : List CosetSolutionWord := [
  ⟨(38682, 30357, 3), 18, 0x1e36962711124305216a9a4⟩,
  ⟨(38682, 30357, 11), 18, 0xc080d630a5ab23504385a4⟩,
  ⟨(38868, 20371, 2), 18, 0xc080d63685a1699a8810e9⟩,
  ⟨(38868, 20371, 4), 18, 0xc080d63685a1699a65342b⟩,
  ⟨(38879, 3590, 9), 18, 0xc5388c54850981830240c4⟩,
  ⟨(38879, 3590, 10), 18, 0xc5388c5335018114d54104⟩,
  ⟨(39030, 7416, 11), 18, 0x885054282206829a4310c1⟩,
  ⟨(39266, 19337, 0), 17, 0x149142821a8805a60ada4⟩,
  ⟨(39266, 19337, 1), 17, 0x4405426a0890c08609a04⟩,
  ⟨(39266, 19337, 10), 17, 0x149142824880b48b0ada4⟩,
  ⟨(39266, 19337, 11), 18, 0x102695256910d099500a490⟩,
  ⟨(39266, 19340, 1), 18, 0x1035150081c860a48824141⟩,
  ⟨(39266, 19340, 4), 18, 0xc0688c03860668501410e4⟩,
  ⟨(39266, 19340, 9), 18, 0x1035150081c8b820280b4e1⟩,
  ⟨(39266, 19340, 10), 18, 0xc0688c0511ab2350d48544⟩,
  ⟨(39266, 19340, 11), 18, 0xc0688c0511a681130490e4⟩,
]

private theorem ahPrefixRepairWords61_checked :
    ahPrefixRepairWords61.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords62 : List CosetSolutionWord := [
  ⟨(39266, 30352, 1), 18, 0xc080d630a02623510385aa⟩,
  ⟨(39266, 30352, 3), 18, 0xc080d630a5a68112d39207⟩,
  ⟨(39266, 30352, 4), 18, 0xc0688c2684cd411ab09c27⟩,
  ⟨(39266, 30352, 8), 18, 0xc0688c268561491ab09c27⟩,
  ⟨(39266, 30352, 9), 18, 0xc0688c268561434260a88a⟩,
  ⟨(39266, 30352, 10), 18, 0xc0688c2684cd4c08622827⟩,
  ⟨(39266, 30352, 11), 18, 0xc0688c268561491ab0a88a⟩,
  ⟨(39266, 30353, 8), 17, 0x14914069826691a9234cd⟩,
  ⟨(39266, 35368, 11), 18, 0xc0688c2505445b42922c8d⟩,
  ⟨(39268, 7384, 0), 18, 0xc0688c2806060a6065b429⟩,
  ⟨(39268, 7384, 3), 18, 0xc0688c2806060ac2a81da8⟩,
  ⟨(39268, 7384, 5), 18, 0xc0688c28060609d6d511a8⟩,
  ⟨(39268, 7384, 11), 18, 0xc0688c28060b82e0a21c29⟩,
  ⟨(39268, 18404, 0), 18, 0xc0688c05c030224304c0f0⟩,
  ⟨(39268, 18404, 3), 18, 0xc550cc0411aa0ac28221a6⟩,
  ⟨(39268, 18404, 7), 18, 0xc550cc04c087818298208b⟩,
]

private theorem ahPrefixRepairWords62_checked :
    ahPrefixRepairWords62.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords63 : List CosetSolutionWord := [
  ⟨(39273, 5887, 1), 18, 0x8829c50308ed1c0f021c08⟩,
  ⟨(39273, 5887, 4), 18, 0xc2811a558d6181e04310c1⟩,
  ⟨(39273, 5887, 10), 18, 0xc5388c36ac24805216a08a⟩,
  ⟨(39273, 16680, 7), 18, 0xc0688c241104441245860a⟩,
  ⟨(39273, 16680, 9), 18, 0xc5388c3485a46a0270ac2d⟩,
  ⟨(39273, 21981, 0), 18, 0xc080d630b607490c15b541⟩,
  ⟨(39273, 21981, 1), 18, 0xc0688c05b5700b60881141⟩,
  ⟨(39273, 21981, 2), 18, 0xc080d630b60b0988609961⟩,
  ⟨(39273, 21981, 4), 18, 0xc080d630b60669a0b09961⟩,
  ⟨(39273, 21981, 6), 18, 0xc080d630b60669a0821daa⟩,
  ⟨(39273, 21981, 10), 18, 0xc080d630b60669a0822a07⟩,
  ⟨(39273, 21981, 11), 18, 0xc080d630b60669a08540e1⟩,
  ⟨(39273, 24237, 3), 18, 0xc0688c221a066c0896aa01⟩,
  ⟨(39273, 26896, 3), 18, 0xc5388c50a02b6ac2459101⟩,
  ⟨(39276, 22744, 0), 18, 0x102801006c029821a1410f0⟩,
  ⟨(39276, 22744, 3), 18, 0x27491425c0280adab240ed⟩,
]

private theorem ahPrefixRepairWords63_checked :
    ahPrefixRepairWords63.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWordsPart7 : List CosetSolutionWord :=
  ahPrefixRepairWords56 ++
  ahPrefixRepairWords57 ++
  ahPrefixRepairWords58 ++
  ahPrefixRepairWords59 ++
  ahPrefixRepairWords60 ++
  ahPrefixRepairWords61 ++
  ahPrefixRepairWords62 ++
  ahPrefixRepairWords63

theorem ahPrefixRepairWordsPart7_checked : ahPrefixRepairWordsPart7.all (CosetSolutionWord.check [7, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, ahPrefixRepairWordsPart7,
    ahPrefixRepairWords56_checked,
    ahPrefixRepairWords57_checked,
    ahPrefixRepairWords58_checked,
    ahPrefixRepairWords59_checked,
    ahPrefixRepairWords60_checked,
    ahPrefixRepairWords61_checked,
    ahPrefixRepairWords62_checked,
    ahPrefixRepairWords63_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
