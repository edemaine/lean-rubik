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

def aPrefixPointWords120 : List CosetSolutionWord := [
  ⟨(24028, 3455, 3), 17, 0xb13520434462b54d014f0⟩,
  ⟨(24028, 3455, 4), 17, 0x3408b205a808cc380120⟩,
  ⟨(24028, 3455, 5), 17, 0x591a6205a808cc380120⟩,
  ⟨(24028, 3455, 7), 17, 0xb13520434462b6021a9b0⟩,
  ⟨(24028, 3455, 8), 17, 0xb13520434462c150014ed⟩,
  ⟨(24028, 3455, 9), 17, 0xb13520434461c0f000cf0⟩,
  ⟨(24028, 3455, 10), 17, 0xb134661b4c06c13059cad⟩,
  ⟨(24028, 3455, 11), 17, 0x495a2580eb0b48d49162⟩,
  ⟨(24033, 20388, 0), 17, 0x44081392080381013008⟩,
  ⟨(24033, 20388, 1), 17, 0xa299a5484b05b4668188b⟩,
  ⟨(24033, 20388, 10), 17, 0x6141462a5a358d423c0e2⟩,
  ⟨(24218, 18240, 0), 17, 0x68011030a080112131121⟩,
  ⟨(24218, 25945, 0), 17, 0x8688cd401a61116141161⟩,
  ⟨(24234, 2536, 3), 17, 0x33a86b140a81ac248202b⟩,
  ⟨(24234, 2536, 8), 17, 0x430a0a228080260981a01⟩,
  ⟨(24234, 20229, 3), 17, 0x53a8a9034662a42469829⟩
]

private theorem aPrefixPointWords120_checked : aPrefixPointWords120.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords121 : List CosetSolutionWord := [
  ⟨(24234, 20229, 11), 17, 0x4401aa2284612dab6a1a1⟩,
  ⟨(25012, 5886, 6), 17, 0x249110690e12a40a1ac46⟩,
  ⟨(25012, 5886, 9), 17, 0x25b57054081799c78a188⟩,
  ⟨(25012, 5886, 11), 17, 0x511a8205a1721817ae27⟩,
  ⟨(25017, 9573, 0), 17, 0x535e5786237b56181c8d⟩,
  ⟨(25017, 9573, 1), 17, 0x6a98071182619b0240f0⟩,
  ⟨(25017, 9573, 3), 17, 0x53202611c06410469c8d⟩,
  ⟨(25017, 9573, 7), 17, 0x53b44801c66136080aa04⟩,
  ⟨(25017, 9573, 9), 17, 0x4341040aa082c08a1a4a8⟩,
  ⟨(25017, 13793, 0), 17, 0x282cb11b4af198304b4e4⟩,
  ⟨(25017, 13793, 4), 17, 0x3534a61a8a8025a453604⟩,
  ⟨(25017, 13793, 5), 17, 0x70b40d3ac1022850500cd⟩,
  ⟨(25017, 13793, 6), 17, 0x282a2b79188634303342a⟩,
  ⟨(25017, 13793, 7), 17, 0x90984482c6a68543680d0⟩,
  ⟨(25017, 13793, 8), 17, 0x281c490404b0342621da7⟩,
  ⟨(25017, 13793, 9), 17, 0x869844698070955002910⟩
]

private theorem aPrefixPointWords121_checked : aPrefixPointWords121.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords122 : List CosetSolutionWord := [
  ⟨(25017, 15133, 11), 17, 0xf038af2b811091a178622⟩,
  ⟨(25017, 19313, 1), 17, 0x6a980711826188d3848d⟩,
  ⟨(25220, 40029, 0), 17, 0x244081392080381013009⟩,
  ⟨(25220, 40029, 1), 17, 0x24860d3c02860d8171588⟩,
  ⟨(25220, 40029, 3), 17, 0x24c081506092b8b01b0a8⟩,
  ⟨(25220, 40029, 4), 17, 0x80944809106a487688f0⟩,
  ⟨(25220, 40029, 6), 17, 0x2440813920960d8171588⟩,
  ⟨(25220, 40029, 7), 17, 0x1315a138e0809a0b0c00b⟩,
  ⟨(25220, 40029, 9), 17, 0x15954454048299ab81101⟩,
  ⟨(25220, 40029, 10), 17, 0x81d81804ee4102981c2e⟩,
  ⟨(25220, 40029, 11), 17, 0x24c081511a61444d03c48⟩,
  ⟨(25458, 12547, 0), 17, 0x681e09680e38208b2c0c4⟩,
  ⟨(25458, 12547, 4), 17, 0x10034a6128472b4880ac24⟩,
  ⟨(25458, 17452, 0), 17, 0x982a066894582c881c124⟩,
  ⟨(25458, 17452, 5), 17, 0x101346901c0a1b48b0a024⟩,
  ⟨(25802, 9604, 2), 15, 0x240668cc02b4290b502⟩
]

private theorem aPrefixPointWords122_checked : aPrefixPointWords122.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords123 : List CosetSolutionWord := [
  ⟨(25802, 9604, 5), 17, 0x71404929c0d1aa07490ca⟩,
  ⟨(25802, 9604, 7), 17, 0x71404929c0d199613a609⟩,
  ⟨(25802, 9604, 11), 17, 0x71c0681344d0402b21c8b⟩,
  ⟨(25802, 12941, 0), 17, 0x3501443140d040d0510d0⟩,
  ⟨(25802, 12941, 7), 17, 0x3501443140d0410153510⟩,
  ⟨(25802, 36779, 4), 17, 0x30489711a7711a43b144⟩,
  ⟨(25802, 36779, 6), 17, 0x304896a810384e3810e5⟩,
  ⟨(25802, 36779, 8), 17, 0x30489711a13bced3862a⟩,
  ⟨(25804, 16701, 1), 16, 0x130af385e36405038da5⟩,
  ⟨(25804, 16701, 4), 17, 0x11140e378de13bce179150⟩,
  ⟨(25804, 16701, 5), 17, 0xc1b08c03861711443bc2f⟩,
  ⟨(25804, 16701, 7), 16, 0x50182801c58286d09caa⟩,
  ⟨(25804, 16701, 11), 17, 0xf040e06089121dca69d84⟩,
  ⟨(25804, 24912, 0), 17, 0x7690c43c0b00a02d584c0⟩,
  ⟨(25804, 24912, 1), 17, 0x511a68348d2ac6d02047⟩,
  ⟨(25804, 24912, 2), 17, 0x24c110311e6729887a028⟩
]

private theorem aPrefixPointWords123_checked : aPrefixPointWords123.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords124 : List CosetSolutionWord := [
  ⟨(25804, 24912, 4), 17, 0x829d702c12230e0682487⟩,
  ⟨(25804, 24912, 11), 17, 0xb81125800c1686086ac6d⟩,
  ⟨(25804, 29136, 2), 17, 0x410ef4b8e44920a61a28⟩,
  ⟨(25804, 29136, 4), 17, 0x410ef439414060762e28⟩,
  ⟨(25804, 29136, 5), 17, 0x3508d04812701c6a680c1⟩,
  ⟨(25804, 34557, 0), 17, 0x53b4682a8661188d0914d⟩,
  ⟨(25804, 34557, 1), 17, 0xa68606809204340a6a900⟩,
  ⟨(25804, 34557, 5), 17, 0x92a4901a4261120122c90⟩,
  ⟨(25804, 34557, 7), 17, 0x45410b0a8a62280b2c04d⟩,
  ⟨(25804, 34557, 11), 17, 0x4690e038d0d21d644104d⟩,
  ⟨(25804, 36596, 3), 17, 0x4334a929a034c0902406d⟩,
  ⟨(25804, 36596, 6), 17, 0x33c00b128a9036066a88d⟩,
  ⟨(25804, 36596, 7), 17, 0x980cd04820629a068188d⟩,
  ⟨(25804, 36596, 8), 17, 0x2354e1b02e2b9046acc1⟩,
  ⟨(25804, 36596, 9), 17, 0x2230c14310a61e0c0c561⟩,
  ⟨(25804, 36596, 11), 17, 0xb68d413b4b0410096ae06⟩
]

private theorem aPrefixPointWords124_checked : aPrefixPointWords124.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords125 : List CosetSolutionWord := [
  ⟨(25812, 29143, 0), 17, 0xe19dc70b5e44ba23480cc⟩,
  ⟨(25812, 29143, 3), 17, 0x4354040d4182e072ac48⟩,
  ⟨(25812, 29143, 7), 17, 0x2340cd540817adca8a588⟩,
  ⟨(25812, 29143, 8), 17, 0x708cc902204804e053502⟩,
  ⟨(25812, 29143, 11), 17, 0x4354048ce1699aa29848⟩,
  ⟨(25818, 2679, 4), 17, 0x48486611aa611a4538e4⟩,
  ⟨(25818, 2679, 5), 17, 0x3360b029a4695b0385a3⟩,
  ⟨(25818, 2679, 9), 17, 0x4360b6288d0c4ed23944⟩,
  ⟨(25818, 25404, 1), 16, 0x619ca0a9887017031130⟩,
  ⟨(25818, 25404, 2), 16, 0x395a56a4502202782469⟩,
  ⟨(25818, 25404, 5), 17, 0x29cb02ac471b4076a426⟩,
  ⟨(25818, 25404, 6), 17, 0x61288d81e054956d34110⟩,
  ⟨(25818, 25404, 7), 17, 0xc339415310e02e074c110⟩,
  ⟨(25818, 25404, 11), 17, 0xd39140502066c164381a0⟩,
  ⟨(25818, 26854, 1), 17, 0x86a889698a7034ab040ea⟩,
  ⟨(25818, 26854, 2), 17, 0xb3852068140585a23814d⟩
]

private theorem aPrefixPointWords125_checked : aPrefixPointWords125.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords126 : List CosetSolutionWord := [
  ⟨(25818, 26854, 6), 17, 0x11144f011c11330ef2282f⟩,
  ⟨(25818, 26854, 8), 17, 0x78187050e035b5454b56d⟩,
  ⟨(25818, 31501, 0), 17, 0x62ada9228a812da822c90⟩,
  ⟨(25818, 31501, 1), 17, 0x5681441284868cd0481a9⟩,
  ⟨(25818, 31501, 7), 17, 0x35094148c4d141613b570⟩,
  ⟨(25818, 31501, 8), 17, 0x2221e961dcb785a133488⟩,
  ⟨(25818, 31501, 10), 17, 0xd040ad48e01311416a068⟩,
  ⟨(25823, 24913, 1), 17, 0x222de6792287a88d30609⟩,
  ⟨(25823, 24913, 9), 17, 0x222da1411aa2ac702a4a8⟩,
  ⟨(25848, 2331, 0), 17, 0x2450d09e2971e270b971⟩,
  ⟨(25848, 2331, 1), 17, 0x919c2d3354530a0124087⟩,
  ⟨(25848, 2331, 2), 17, 0x105056d818472344e891cf⟩,
  ⟨(25848, 2331, 4), 17, 0x81a9a8684e558a0124087⟩,
  ⟨(25848, 2331, 5), 17, 0x3c189899ea7b48c4bccc⟩,
  ⟨(25848, 2331, 7), 17, 0xd19a015c0ab21890400c5⟩,
  ⟨(25848, 2331, 9), 17, 0x44057059c902a40703429⟩
]

private theorem aPrefixPointWords126_checked : aPrefixPointWords126.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords127 : List CosetSolutionWord := [
  ⟨(25848, 2331, 10), 17, 0x81a8305c0e558a0124087⟩,
  ⟨(25848, 2331, 11), 16, 0x22c70380e3480f022010⟩,
  ⟨(25848, 15082, 3), 17, 0x7811101c02a0352440488⟩,
  ⟨(25848, 15082, 4), 17, 0x6034f0519a150d2369da7⟩,
  ⟨(25848, 31666, 1), 17, 0x61a600824a8028243410d⟩,
  ⟨(25848, 34452, 0), 17, 0x61ae0282ca8020266c14d⟩,
  ⟨(25848, 34452, 11), 17, 0xb199a2698a90242b6c14d⟩,
  ⟨(25892, 2982, 2), 17, 0x1050ccd4282b2b564305ab⟩,
  ⟨(25892, 2982, 3), 17, 0x71c06729c06028ad021ab⟩,
  ⟨(25892, 2982, 6), 17, 0x81d848114f5c1a669c2f⟩,
  ⟨(25892, 2982, 7), 17, 0x62982438d013092d0a206⟩,
  ⟨(25892, 2982, 8), 17, 0x25b486206088396e0c511⟩,
  ⟨(25892, 2982, 10), 17, 0x23120b206088396e0c511⟩,
  ⟨(25892, 2982, 11), 17, 0x23342b20609838ce24531⟩,
  ⟨(25988, 20084, 7), 16, 0x59570410e1401223c060⟩,
  ⟨(25988, 39884, 4), 17, 0x103952d3ac281b5304b489⟩
]

private theorem aPrefixPointWords127_checked : aPrefixPointWords127.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart15 : List CosetSolutionWord :=
  aPrefixPointWords120 ++
  aPrefixPointWords121 ++
  aPrefixPointWords122 ++
  aPrefixPointWords123 ++
  aPrefixPointWords124 ++
  aPrefixPointWords125 ++
  aPrefixPointWords126 ++
  aPrefixPointWords127

theorem aPrefixPointWordsPart15_checked : aPrefixPointWordsPart15.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart15,
    aPrefixPointWords120_checked,
    aPrefixPointWords121_checked,
    aPrefixPointWords122_checked,
    aPrefixPointWords123_checked,
    aPrefixPointWords124_checked,
    aPrefixPointWords125_checked,
    aPrefixPointWords126_checked,
    aPrefixPointWords127_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
