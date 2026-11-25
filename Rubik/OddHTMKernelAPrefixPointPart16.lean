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

def aPrefixPointWords128 : List CosetSolutionWord := [
  ⟨(25988, 39884, 6), 17, 0x90412132a09694c23b460⟩,
  ⟨(25988, 39884, 7), 17, 0x86a2013854579e29711c7⟩,
  ⟨(25988, 39884, 8), 17, 0x49209834266c5112396e⟩,
  ⟨(25988, 39884, 11), 17, 0x406088348b6c5310b8ce⟩,
  ⟨(26041, 31922, 3), 17, 0x911c8d4320701d4550189⟩,
  ⟨(26041, 31922, 7), 17, 0x111340f29e0312c880a429⟩,
  ⟨(26226, 13367, 1), 17, 0xd5050122423385a26aa0a⟩,
  ⟨(26226, 13367, 6), 16, 0x315644860608d0412a04⟩,
  ⟨(26226, 13367, 9), 16, 0x594c14c10480900828a0⟩,
  ⟨(26226, 13367, 10), 17, 0xd5050122423385a269da7⟩,
  ⟨(26226, 18154, 2), 17, 0xd3856121825505a069e07⟩,
  ⟨(26226, 18154, 6), 16, 0x40d21341648016281c62⟩,
  ⟨(26226, 18154, 7), 17, 0xd3856121825505a06a9aa⟩,
  ⟨(26226, 18154, 9), 16, 0x40d24585a8094c401e01⟩,
  ⟨(26226, 34452, 2), 17, 0x82b5454b50a134e5500a9⟩,
  ⟨(26226, 34452, 5), 17, 0x801da1510c48020781847⟩
]

private theorem aPrefixPointWords128_checked : aPrefixPointWords128.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords129 : List CosetSolutionWord := [
  ⟨(26226, 35835, 1), 17, 0xb1b4e3335670354338866⟩,
  ⟨(26226, 35835, 4), 17, 0x82ada26ac6611a04591a7⟩,
  ⟨(26520, 3027, 0), 17, 0x90404b094e312e090b50d⟩,
  ⟨(26520, 3027, 3), 17, 0xb12e06690cd3810402da6⟩,
  ⟨(26520, 3027, 4), 17, 0xd38521220070b4703c02a⟩,
  ⟨(26520, 3027, 7), 17, 0xd385612184d5114569daa⟩,
  ⟨(26520, 7267, 1), 17, 0x869da2691b0340ed298aa⟩,
  ⟨(26520, 7267, 2), 17, 0x5688b1235514848881c2f⟩,
  ⟨(26520, 7267, 4), 17, 0x72820368910119a92c127⟩,
  ⟨(26520, 7267, 6), 17, 0x53a8082b44b0202469a08⟩,
  ⟨(26520, 7267, 10), 17, 0x982a02811b05b5502acaa⟩,
  ⟨(26520, 7267, 11), 17, 0x613445340c04820080a03⟩,
  ⟨(26520, 18147, 1), 17, 0xd51161218470c0ad3c02a⟩,
  ⟨(26520, 18147, 2), 17, 0x26a488825aa2012538d62⟩,
  ⟨(26520, 18147, 3), 17, 0x282609225a709500508c3⟩,
  ⟨(26520, 18147, 4), 16, 0x334ed040275b4ed1a467⟩
]

private theorem aPrefixPointWords129_checked : aPrefixPointWords129.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords130 : List CosetSolutionWord := [
  ⟨(26520, 18147, 5), 17, 0xd51161218470c0ad53487⟩,
  ⟨(26520, 18147, 6), 17, 0x10390c122c4a0b4b03c087⟩,
  ⟨(26520, 18147, 7), 17, 0xb82a006a8e4440ed1204a⟩,
  ⟨(26520, 18147, 8), 17, 0x26a1a8222072012538d62⟩,
  ⟨(26520, 18147, 9), 16, 0x5c1500342a341501a067⟩,
  ⟨(26520, 18147, 10), 17, 0x10390c122c4a0b4b05342a⟩,
  ⟨(26520, 18147, 11), 17, 0x82ac4d4950d1b44481164⟩,
  ⟨(26520, 30940, 7), 17, 0xf034511a9a50220b099a7⟩,
  ⟨(26520, 30946, 1), 17, 0x61a600824a80212d81889⟩,
  ⟨(26520, 30946, 3), 17, 0xb6a04614068190cd3054d⟩,
  ⟨(26520, 30946, 4), 17, 0x61a600824a801c24334ca⟩,
  ⟨(26520, 31660, 3), 17, 0x1140e2280a0533cf15114d⟩,
  ⟨(26520, 32366, 0), 17, 0x981808034a61a42b8288a⟩,
  ⟨(26570, 4731, 5), 17, 0x1889a0794e5019a90a090⟩,
  ⟨(26570, 4731, 10), 17, 0x3591433852311a0a8116d⟩,
  ⟨(26570, 9730, 7), 17, 0xa0c10d3c105540b1434cf⟩
]

private theorem aPrefixPointWords130_checked : aPrefixPointWords130.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords131 : List CosetSolutionWord := [
  ⟨(26572, 32300, 6), 17, 0x100a1aa205055b4662a4a9⟩,
  ⟨(26572, 32300, 7), 17, 0xa685686856330e082986d⟩,
  ⟨(26572, 32300, 8), 17, 0x650944481703348709ca9⟩,
  ⟨(26572, 35781, 7), 17, 0x53c06829c461b6098288d⟩,
  ⟨(26577, 29440, 5), 17, 0x101ac4a6812d80524684a9⟩,
  ⟨(26577, 29440, 7), 17, 0x1335253a4a71b54281104⟩,
  ⟨(26577, 29440, 11), 17, 0x11034a7689a43c4872ad04⟩,
  ⟨(26577, 33472, 7), 17, 0xf140c26088c236243b904⟩,
  ⟨(26580, 2904, 1), 17, 0x26a8ab1c0a91b48669970⟩,
  ⟨(26580, 2904, 2), 17, 0x26a1c2611c06242d304f0⟩,
  ⟨(26580, 2904, 3), 17, 0x80ac4469867804e3800c4⟩,
  ⟨(26580, 2904, 4), 17, 0x26a848034460402681c87⟩,
  ⟨(26580, 2904, 5), 17, 0x26a1c2611c06220159150⟩,
  ⟨(26580, 2904, 8), 16, 0x13542401a230201410f0⟩,
  ⟨(26580, 2904, 9), 17, 0xa0c0105180d21c4d380c1⟩,
  ⟨(26580, 2904, 11), 17, 0x102a602309a80182b825a4⟩
]

private theorem aPrefixPointWords131_checked : aPrefixPointWords131.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords132 : List CosetSolutionWord := [
  ⟨(26580, 7369, 1), 17, 0x9285a44c0e468e09118a7⟩,
  ⟨(26580, 7369, 2), 17, 0x53203605c5641100aa01⟩,
  ⟨(26580, 7369, 10), 17, 0x880d63434ab2b42809da8⟩,
  ⟨(26580, 18390, 0), 17, 0xe21da40b5645bcc4405e0⟩,
  ⟨(26580, 18390, 7), 17, 0x33c00c1c0ae1b489804e1⟩,
  ⟨(26580, 23718, 0), 17, 0x9819a76a0901c1406a08a⟩,
  ⟨(26586, 20366, 4), 17, 0x10121aa2986a0400d5360b⟩,
  ⟨(26586, 22411, 8), 17, 0x3490e0505650242724110⟩,
  ⟨(26586, 22411, 10), 17, 0x3490e0505650220769130⟩,
  ⟨(26610, 2256, 0), 17, 0x5c081392080381013006⟩,
  ⟨(26610, 2256, 2), 17, 0x5920d540896098470186⟩,
  ⟨(26610, 2256, 3), 17, 0x34081506092b8b01b0ab⟩,
  ⟨(26610, 2256, 8), 17, 0x3060d534890381013006⟩,
  ⟨(26610, 2256, 11), 17, 0x591b03c08b1444d03c4b⟩,
  ⟨(27240, 10081, 0), 16, 0x3892538d6280201388f0⟩,
  ⟨(27240, 10081, 6), 17, 0x221c2d3ac8d1a4b01180a⟩
]

private theorem aPrefixPointWords132_checked : aPrefixPointWords132.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords133 : List CosetSolutionWord := [
  ⟨(27240, 10081, 9), 17, 0x10390d031121581a46a80a⟩,
  ⟨(27240, 10081, 10), 17, 0xb128aa02ce469d4538ce2⟩,
  ⟨(27240, 24919, 3), 17, 0x2435015b44b19ca912089⟩,
  ⟨(27240, 24919, 7), 17, 0x484ec4bced2188a899c9⟩,
  ⟨(27240, 29143, 2), 17, 0x971a2019a012b5405440c⟩,
  ⟨(27240, 29143, 4), 17, 0x490ef439414060762e29⟩,
  ⟨(27240, 29143, 6), 17, 0x5b4e0594e18220a1a04b⟩,
  ⟨(27240, 29143, 7), 17, 0xb3b5700a068685a3504ab⟩,
  ⟨(27240, 29143, 8), 17, 0x44984b1a4691120283525⟩,
  ⟨(27240, 29143, 9), 17, 0x45c0892c0060b43043563⟩,
  ⟨(27240, 29143, 11), 17, 0x5b4e031550340271a44b⟩,
  ⟨(27240, 30841, 2), 17, 0x45c0a82ada340da151e01⟩,
  ⟨(27240, 30841, 4), 17, 0x45c0a82ada340da169147⟩,
  ⟨(27240, 30841, 6), 17, 0x486016a02d48cc250103⟩,
  ⟨(27240, 30841, 8), 17, 0xb1ac8d2ac28011a121d61⟩,
  ⟨(27240, 37206, 0), 17, 0xb2a40d5150d30ccd50504⟩
]

private theorem aPrefixPointWords133_checked : aPrefixPointWords133.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords134 : List CosetSolutionWord := [
  ⟨(27240, 37206, 1), 17, 0x868d6d401ab2988682c2d⟩,
  ⟨(27240, 37206, 3), 16, 0x326004054358d421c0ad⟩,
  ⟨(27240, 37206, 8), 17, 0xd30d018013053544415a3⟩,
  ⟨(27240, 37206, 9), 17, 0x64c04b09ca829c0580db0⟩,
  ⟨(27260, 30041, 0), 17, 0xd024880a8b03260442823⟩,
  ⟨(27260, 30041, 1), 17, 0xf1346a681a453c8a1c126⟩,
  ⟨(27260, 30041, 2), 17, 0x488e480c2a8342a68d61⟩,
  ⟨(27260, 30041, 3), 17, 0x5c4ed0b20a0920a23121⟩,
  ⟨(27260, 30041, 4), 17, 0x48ce4809ee245c438961⟩,
  ⟨(27260, 30041, 5), 17, 0x78060082447240a71aa09⟩,
  ⟨(27260, 30041, 7), 16, 0x8054369d23385a0828ab⟩,
  ⟨(27260, 30041, 8), 17, 0x100c0e082ce3385a0828ab⟩,
  ⟨(27260, 30041, 11), 17, 0xf1346a681a453c8a1a4c1⟩,
  ⟨(27260, 38489, 0), 17, 0x5c54d23207092070b121⟩,
  ⟨(27260, 38489, 5), 17, 0x489443b4445408768161⟩,
  ⟨(27260, 38489, 6), 17, 0x14b4c3518502a9a580561⟩
]

private theorem aPrefixPointWords134_checked : aPrefixPointWords134.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords135 : List CosetSolutionWord := [
  ⟨(27452, 30486, 1), 17, 0x2305ab205a86bd6f2310c⟩,
  ⟨(27452, 30486, 2), 17, 0xb2ac2450d21589100a5ab⟩,
  ⟨(27452, 30486, 3), 17, 0xa1b46a2a80b01cb002606⟩,
  ⟨(27452, 30486, 5), 17, 0x6aa24690ee3360b8282e⟩,
  ⟨(27452, 30486, 7), 17, 0xd38d703a4262c0c458606⟩,
  ⟨(27452, 30486, 8), 17, 0x23408b205a96bccf0b12c⟩,
  ⟨(27452, 30486, 11), 17, 0x25c026205a86bd6f2310c⟩,
  ⟨(27690, 30600, 0), 17, 0x33481511a903c0d1440b⟩,
  ⟨(27690, 30600, 3), 17, 0x5b481385a82bcad1c4a6⟩,
  ⟨(27690, 30600, 7), 17, 0x311b03b48888a247822b⟩,
  ⟨(27690, 30600, 8), 17, 0x5b4813920b1305003846⟩,
  ⟨(27690, 30600, 11), 17, 0x3120d534861305003846⟩,
  ⟨(27980, 3630, 0), 17, 0xb0260080cc330a03800e5⟩,
  ⟨(27980, 3630, 1), 17, 0xc540e2834e570a2669c31⟩,
  ⟨(27980, 3630, 3), 17, 0x91857021950300c56c087⟩,
  ⟨(27980, 3630, 4), 17, 0x24b4298342b8312c23ccf⟩
]

private theorem aPrefixPointWords135_checked : aPrefixPointWords135.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart16 : List CosetSolutionWord :=
  aPrefixPointWords128 ++
  aPrefixPointWords129 ++
  aPrefixPointWords130 ++
  aPrefixPointWords131 ++
  aPrefixPointWords132 ++
  aPrefixPointWords133 ++
  aPrefixPointWords134 ++
  aPrefixPointWords135

theorem aPrefixPointWordsPart16_checked : aPrefixPointWordsPart16.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart16,
    aPrefixPointWords128_checked,
    aPrefixPointWords129_checked,
    aPrefixPointWords130_checked,
    aPrefixPointWords131_checked,
    aPrefixPointWords132_checked,
    aPrefixPointWords133_checked,
    aPrefixPointWords134_checked,
    aPrefixPointWords135_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
