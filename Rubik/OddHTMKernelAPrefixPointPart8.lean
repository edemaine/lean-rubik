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

def aPrefixPointWords64 : List CosetSolutionWord := [
  ⟨(12332, 30041, 3), 17, 0x331500c5a7091a724501⟩,
  ⟨(12332, 30041, 6), 17, 0xa685a06a04a234aa19da8⟩,
  ⟨(12332, 30041, 7), 17, 0x4094468c276c02780cc1⟩,
  ⟨(12332, 30041, 8), 17, 0xd0b540699435060069ca6⟩,
  ⟨(12332, 30041, 9), 17, 0x40d44689cf231e4508c1⟩,
  ⟨(12332, 30041, 10), 17, 0xe14067802043b8871b568⟩,
  ⟨(12332, 30041, 11), 17, 0xe14067802043b8871ad01⟩,
  ⟨(12332, 38489, 0), 17, 0x330f0245aa091aa0c501⟩,
  ⟨(12332, 38489, 5), 17, 0x1441633ac4d29e05684c1⟩,
  ⟨(12332, 38489, 6), 17, 0x408e4540443b48a800c1⟩,
  ⟨(12989, 21297, 0), 17, 0x72344d511aa1ae0d5c0e1⟩,
  ⟨(12989, 21297, 1), 16, 0x72a0a7242922461785ea⟩,
  ⟨(12989, 21297, 2), 17, 0xd0352130da5585a86a446⟩,
  ⟨(12989, 21297, 3), 17, 0xa240503920719a0d334e4⟩,
  ⟨(12989, 21297, 5), 17, 0x25b8914bce9811a45b531⟩,
  ⟨(12989, 21297, 6), 17, 0x1051c901a8061286d1ada8⟩
]

private theorem aPrefixPointWords64_checked : aPrefixPointWords64.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords65 : List CosetSolutionWord := [
  ⟨(12989, 21297, 8), 17, 0x72344d511aa1988133541⟩,
  ⟨(12989, 21297, 9), 17, 0x24b488834868310c0bd6f⟩,
  ⟨(12989, 21297, 10), 17, 0x248609206068312c23ccf⟩,
  ⟨(12989, 21297, 11), 17, 0xa24050392071ac815c144⟩,
  ⟨(12989, 21300, 0), 17, 0x769604508cd1b4e450e08⟩,
  ⟨(12989, 21300, 1), 17, 0x10505aa0283002c815b4e1⟩,
  ⟨(12989, 21300, 4), 17, 0x922602815a6821a71b501⟩,
  ⟨(12989, 21300, 6), 17, 0xd3860701c2d02e0d5b544⟩,
  ⟨(12989, 21300, 9), 17, 0x4ba0b7062889c24405a6⟩,
  ⟨(12989, 21300, 10), 17, 0x10505aa0283001a0d34141⟩,
  ⟨(12989, 21987, 0), 17, 0xa68e043812d2b5443960b⟩,
  ⟨(12989, 21987, 2), 17, 0x10385a711c301208143541⟩,
  ⟨(12989, 21987, 5), 17, 0x621a0080da982daa2b561⟩,
  ⟨(12989, 21987, 6), 17, 0x233208605eb7a824585a9⟩,
  ⟨(12989, 21987, 7), 17, 0x10385a711c301260d4c0e1⟩,
  ⟨(12989, 21987, 9), 17, 0xd5060a1282d1220d434e4⟩
]

private theorem aPrefixPointWords65_checked : aPrefixPointWords65.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords66 : List CosetSolutionWord := [
  ⟨(12989, 21998, 0), 17, 0xa2340d391a72a20d44141⟩,
  ⟨(12989, 21998, 1), 17, 0xd134c1495a3405ab69809⟩,
  ⟨(12989, 21998, 2), 16, 0x61e0761826218a188627⟩,
  ⟨(12989, 21998, 3), 17, 0x7240105120a2a60d4b544⟩,
  ⟨(12989, 21998, 4), 17, 0x4308f344ca811a4434cf⟩,
  ⟨(12989, 21998, 6), 17, 0x3348b834898396e0c511⟩,
  ⟨(12989, 21998, 7), 17, 0x3060620609838ce24531⟩,
  ⟨(12989, 21998, 8), 17, 0x7240105120a2a081440e4⟩,
  ⟨(12989, 21998, 9), 17, 0x103a89029c4901cad2a1ab⟩,
  ⟨(12989, 21998, 11), 17, 0xa2340d391a72a4814b4e1⟩,
  ⟨(13024, 14439, 0), 16, 0x58ccd1282b020aa34121⟩,
  ⟨(13024, 14439, 1), 17, 0xb199a250560415244c126⟩,
  ⟨(13024, 14439, 5), 17, 0x1002da71a4a71404d3b609⟩,
  ⟨(13024, 14439, 10), 17, 0x5584e351127014cd50561⟩,
  ⟨(13024, 20776, 1), 17, 0x531142385031182a240c1⟩,
  ⟨(13024, 20776, 3), 17, 0x43c1a280148834080ac49⟩
]

private theorem aPrefixPointWords66_checked : aPrefixPointWords66.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords67 : List CosetSolutionWord := [
  ⟨(13024, 20776, 4), 17, 0x1123c0e0c5044442a82488⟩,
  ⟨(13056, 5161, 3), 17, 0x23406b128a91260623541⟩,
  ⟨(13056, 5161, 5), 17, 0x90c0c14820a0408d22087⟩,
  ⟨(13056, 5161, 9), 17, 0x2218461400811da134089⟩,
  ⟨(13063, 21284, 0), 17, 0x3691a703cad1c466804e1⟩,
  ⟨(13063, 21284, 2), 17, 0x33b425494e3588ca69141⟩,
  ⟨(13070, 8530, 0), 17, 0x904162340081c0f010d4d⟩,
  ⟨(13070, 8530, 1), 17, 0x904162340081b60029db0⟩,
  ⟨(13070, 8530, 3), 17, 0x2434888348b2010080d63⟩,
  ⟨(13070, 8530, 4), 17, 0x2406092060b2012068cc3⟩,
  ⟨(13070, 8530, 5), 17, 0x904162340082c0f01154d⟩,
  ⟨(13070, 8530, 6), 17, 0x240608834862012068cc3⟩,
  ⟨(13070, 8530, 8), 17, 0x904162340081b4ed10d50⟩,
  ⟨(13070, 8530, 9), 17, 0x4315a138e0809a0b0c006⟩,
  ⟨(13070, 8530, 10), 16, 0x4820b11a00409b02360a⟩,
  ⟨(13070, 8530, 11), 17, 0x230a0540d0a2403030505⟩
]

private theorem aPrefixPointWords67_checked : aPrefixPointWords67.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords68 : List CosetSolutionWord := [
  ⟨(13072, 21, 0), 17, 0xf1c0e309da30bd87830b0⟩,
  ⟨(13072, 849, 1), 17, 0x113aa2a882213b08d391c3⟩,
  ⟨(13072, 849, 2), 17, 0x14b4c35186a2b4e0810d0⟩,
  ⟨(13072, 849, 3), 17, 0x48141689416c150208d0⟩,
  ⟨(13072, 849, 5), 17, 0x78060082447240a71aa08⟩,
  ⟨(13072, 849, 6), 17, 0x70202a82c503350909869⟩,
  ⟨(13072, 849, 8), 16, 0x485405409011a062a5a3⟩,
  ⟨(13072, 849, 9), 17, 0x113a84a015c5684ea0bcec⟩,
  ⟨(13072, 849, 10), 17, 0x5b0ed0b20a091aa23910⟩,
  ⟨(13072, 6503, 0), 17, 0xf5086c50da22288e244e1⟩,
  ⟨(13072, 6503, 5), 17, 0x7228ef5060069c6d13c4d⟩,
  ⟨(13075, 30398, 2), 17, 0x53bcc3434b1540105016d⟩,
  ⟨(13075, 30398, 4), 17, 0x25860620608208c269525⟩,
  ⟨(13075, 30398, 6), 17, 0x23342b20608208c269525⟩,
  ⟨(13075, 30398, 7), 17, 0x62982438d013090182086⟩,
  ⟨(13075, 30398, 11), 17, 0x248203594eb2403048563⟩
]

private theorem aPrefixPointWords68_checked : aPrefixPointWords68.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords69 : List CosetSolutionWord := [
  ⟨(13199, 4524, 0), 17, 0x4810d0405506a46902866⟩,
  ⟨(13199, 4524, 3), 17, 0xa2340d3920a11881334e1⟩,
  ⟨(13199, 4524, 5), 17, 0x1038da1395700402714110⟩,
  ⟨(13199, 4524, 8), 17, 0x80c1414c0260b446134a8⟩,
  ⟨(13199, 4524, 9), 17, 0x4828070b448695a1509a8⟩,
  ⟨(13199, 4524, 11), 17, 0x1024130584e409806134a8⟩,
  ⟨(13199, 9451, 2), 17, 0x23920b6ade67858962a08⟩,
  ⟨(13199, 9451, 3), 17, 0x622030204f0698a611ca9⟩,
  ⟨(13199, 9451, 8), 17, 0xb2248d3860d0ac0b1a808⟩,
  ⟨(13199, 15084, 8), 16, 0x5b4268342b39046134a8⟩,
  ⟨(13548, 14435, 2), 17, 0x82aa0231550494e3508e5⟩,
  ⟨(13548, 14435, 8), 17, 0x78187050e035b54540561⟩,
  ⟨(13548, 21511, 2), 16, 0x395a56a4502202782468⟩,
  ⟨(13548, 21511, 5), 17, 0xc339415310e0182681d64⟩,
  ⟨(13548, 21511, 6), 17, 0x61289069e054956d59104⟩,
  ⟨(13548, 21511, 8), 17, 0x614144834e54956d59104⟩
]

private theorem aPrefixPointWords69_checked : aPrefixPointWords69.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords70 : List CosetSolutionWord := [
  ⟨(13548, 21511, 9), 17, 0xb2b5704b469110c148570⟩,
  ⟨(13548, 21511, 11), 16, 0x619ca0a988701705b524⟩,
  ⟨(13548, 35536, 1), 17, 0x5681441284868cd0481a8⟩,
  ⟨(13548, 35536, 4), 17, 0x4540a922904809701c006⟩,
  ⟨(13548, 35536, 5), 17, 0x35094148c4d1413039104⟩,
  ⟨(13548, 35536, 8), 17, 0x35094148c4d141043b524⟩,
  ⟨(13548, 36381, 4), 17, 0x4360613430388e1540a7⟩,
  ⟨(13548, 36381, 8), 17, 0x5848b712045382a810ee⟩,
  ⟨(13548, 36381, 9), 17, 0x43606034305154154067⟩,
  ⟨(13707, 35447, 0), 17, 0x6141004c04b2c150014ed⟩,
  ⟨(13707, 35447, 2), 17, 0x6141004c04b2b6021a9b0⟩,
  ⟨(13707, 35447, 3), 17, 0x5b48b834882096281505⟩,
  ⟨(13707, 35447, 4), 17, 0x6141004c04b1c0f000cf0⟩,
  ⟨(13707, 35447, 5), 17, 0x5860620608208c269525⟩,
  ⟨(13707, 35447, 6), 17, 0x448da15160b0a6080c049⟩,
  ⟨(13707, 35447, 7), 16, 0x30a0802602581b023607⟩
]

private theorem aPrefixPointWords70_checked : aPrefixPointWords70.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords71 : List CosetSolutionWord := [
  ⟨(13707, 35447, 8), 17, 0x48203594eb2403048563⟩,
  ⟨(13707, 35447, 9), 17, 0x3342b20608208c269525⟩,
  ⟨(13707, 35447, 11), 17, 0x6141004c04b2b54d014f0⟩,
  ⟨(13711, 16, 0), 17, 0x112c1450a9a50c5ca83870⟩,
  ⟨(13711, 850, 0), 17, 0x11380ae395a021c8c23d41⟩,
  ⟨(13711, 850, 4), 17, 0xa21d51386026a8ad0440d⟩,
  ⟨(13711, 6494, 1), 17, 0x1335253a4a71b54281130⟩,
  ⟨(13711, 6494, 2), 17, 0xf3a9e7789e15388d51185⟩,
  ⟨(13711, 6494, 3), 17, 0x2308e1680e16c0f020130⟩,
  ⟨(13711, 6494, 4), 17, 0xa806028180a2406a29e0b⟩,
  ⟨(13711, 6494, 6), 17, 0xf3a80710d83684ea0c54e⟩,
  ⟨(13711, 6494, 7), 17, 0x24394d0ba07091a723170⟩,
  ⟨(13711, 6494, 9), 17, 0xa12c27820104b5660a4a6⟩,
  ⟨(13711, 6494, 11), 16, 0x304e23c09002609199a5⟩,
  ⟨(13714, 8409, 1), 17, 0x3545255b46f3c0503890d⟩,
  ⟨(13714, 8409, 5), 17, 0x406092060b2012068cc3⟩
]

private theorem aPrefixPointWords71_checked : aPrefixPointWords71.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart8 : List CosetSolutionWord :=
  aPrefixPointWords64 ++
  aPrefixPointWords65 ++
  aPrefixPointWords66 ++
  aPrefixPointWords67 ++
  aPrefixPointWords68 ++
  aPrefixPointWords69 ++
  aPrefixPointWords70 ++
  aPrefixPointWords71

theorem aPrefixPointWordsPart8_checked : aPrefixPointWordsPart8.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart8,
    aPrefixPointWords64_checked,
    aPrefixPointWords65_checked,
    aPrefixPointWords66_checked,
    aPrefixPointWords67_checked,
    aPrefixPointWords68_checked,
    aPrefixPointWords69_checked,
    aPrefixPointWords70_checked,
    aPrefixPointWords71_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
