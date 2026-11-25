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

def aPrefixPointWords136 : List CosetSolutionWord := [
  ⟨(27980, 3630, 5), 17, 0x80416334009111a86c10d⟩,
  ⟨(27980, 3630, 6), 17, 0x81e216854f490286a82f⟩,
  ⟨(27980, 3630, 8), 17, 0x2434892060b8310c0bd6f⟩,
  ⟨(27980, 3630, 9), 17, 0x243488834868310c0bd6f⟩,
  ⟨(27980, 3630, 10), 17, 0x240609206068312c23ccf⟩,
  ⟨(27980, 3630, 11), 17, 0x24b428206068312c23ccf⟩,
  ⟨(28010, 3648, 3), 17, 0x4c081386061b0702b868⟩,
  ⟨(28010, 3648, 11), 17, 0x4120d5408803c0d14408⟩,
  ⟨(28034, 20229, 0), 17, 0x103850d82ce2684e3805a7⟩,
  ⟨(28034, 20229, 3), 17, 0x1038521219455403019c2d⟩,
  ⟨(28034, 20229, 5), 17, 0x10381a4388d01c0e438a0b⟩,
  ⟨(28034, 20229, 6), 17, 0xd502045096d1b544509a6⟩,
  ⟨(28034, 20229, 8), 17, 0x10099a8834293900829c46⟩,
  ⟨(28034, 20948, 0), 17, 0x62acc1490ed209230c08a⟩,
  ⟨(28034, 20948, 1), 17, 0x1051121220ad3a8871342a⟩,
  ⟨(28034, 20948, 4), 17, 0xd384e33c08d19a0d5914d⟩
]

private theorem aPrefixPointWords136_checked : aPrefixPointWords136.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords137 : List CosetSolutionWord := [
  ⟨(28034, 20948, 8), 17, 0x1434298342a4100903466⟩,
  ⟨(28034, 20948, 9), 17, 0xa0b46d5060a02c813114d⟩,
  ⟨(28034, 20948, 10), 17, 0xd39101224b03a88a14027⟩,
  ⟨(28034, 21908, 3), 17, 0xd3850d82ce0804e5691aa⟩,
  ⟨(28034, 39813, 0), 17, 0x24c10d0b489899e162587⟩,
  ⟨(28050, 2541, 2), 17, 0xd39102615e7745415384e⟩,
  ⟨(28050, 2541, 4), 17, 0xd5112122047811a35114d⟩,
  ⟨(28050, 2541, 7), 17, 0x1051122895ca63ce13bc4f⟩,
  ⟨(28050, 2541, 9), 17, 0xd5112122047811a3384ed⟩,
  ⟨(28050, 12644, 1), 17, 0xa2340d3920a12e0d3054d⟩,
  ⟨(28050, 12644, 3), 17, 0x10385612214068540685a7⟩,
  ⟨(28050, 12644, 5), 17, 0xa2340d3920a118815854d⟩,
  ⟨(28050, 12644, 6), 17, 0x10504e03b4902ae0d3054d⟩,
  ⟨(28050, 12644, 8), 17, 0x90b4e14342b0c04b140a8⟩,
  ⟨(28050, 12644, 10), 17, 0x10504e03b490298815854d⟩,
  ⟨(28050, 17660, 0), 17, 0x92342d485480952580948⟩
]

private theorem aPrefixPointWords137_checked : aPrefixPointWords137.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords138 : List CosetSolutionWord := [
  ⟨(28050, 17660, 2), 17, 0xa24050391aa02081490ed⟩,
  ⟨(28050, 17660, 7), 17, 0xd504e23c08d1a60d410ed⟩,
  ⟨(28050, 17660, 8), 16, 0x3402b8342a3104b140a8⟩,
  ⟨(28050, 17660, 11), 17, 0xd0ac8b099a80980619c08⟩,
  ⟨(28050, 25964, 11), 15, 0x248b691a149c4903466⟩,
  ⟨(28050, 30336, 2), 17, 0x4920d3c086701c4609c8⟩,
  ⟨(28050, 30336, 3), 17, 0xa22a038060a19a0d584ed⟩,
  ⟨(28050, 30336, 7), 17, 0x411b05348b781e4889e9⟩,
  ⟨(28780, 31638, 3), 17, 0xa692033816182141304ad⟩,
  ⟨(28780, 31638, 6), 17, 0x62246a21a053088781d70⟩,
  ⟨(28780, 31638, 8), 17, 0x76c1701185032489694c3⟩,
  ⟨(28780, 31638, 11), 15, 0x248629c8980d2021da6⟩,
  ⟨(28780, 40153, 0), 17, 0x85b4460a8a90348d11c45⟩,
  ⟨(28780, 40153, 2), 17, 0x6135044b4861a0a1341a8⟩,
  ⟨(28780, 40153, 3), 17, 0x369da53c100402061200d⟩,
  ⟨(28780, 40153, 4), 17, 0x804e2781a28890d805a7⟩
]

private theorem aPrefixPointWords138_checked : aPrefixPointWords138.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords139 : List CosetSolutionWord := [
  ⟨(28780, 40153, 6), 17, 0x582a033c100402061200d⟩,
  ⟨(28780, 40153, 10), 17, 0x15b52d38910415256ace3⟩,
  ⟨(28780, 40153, 11), 17, 0x35093030902695aa0950d⟩,
  ⟨(28788, 35253, 8), 16, 0x8cf0030702b8a80a9b0⟩,
  ⟨(28799, 21, 3), 16, 0x33467201456a48a3c06d⟩,
  ⟨(28799, 21, 4), 17, 0x221a01492072986d2a0a8⟩,
  ⟨(28799, 21, 6), 17, 0x80b561401a70349022487⟩,
  ⟨(29428, 738, 8), 17, 0xc1446c1c44c0c024705c0⟩,
  ⟨(29428, 34552, 0), 17, 0x253203605c56412169c90⟩,
  ⟨(29428, 34552, 1), 17, 0x33c00611ca8036060a9a4⟩,
  ⟨(29428, 34552, 3), 17, 0x2535e0792227b4c481c90⟩,
  ⟨(29428, 34552, 5), 17, 0x443510510281b48a2ac66⟩,
  ⟨(29428, 34552, 7), 17, 0x2829e2891e07a1b0234ed⟩,
  ⟨(29428, 36596, 7), 17, 0x2829e2891e07a09038490⟩,
  ⟨(29428, 37220, 0), 17, 0x698ac1c0ae1ac2d44144⟩,
  ⟨(29428, 37220, 1), 17, 0xb0a0046a4aa805458090d⟩
]

private theorem aPrefixPointWords139_checked : aPrefixPointWords139.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords140 : List CosetSolutionWord := [
  ⟨(29428, 37220, 4), 17, 0x6a9c9611e67c02d4402a⟩,
  ⟨(29428, 37220, 5), 17, 0x6820048204708d4d128cd⟩,
  ⟨(29428, 37220, 6), 17, 0x5540682a86612e0453604⟩,
  ⟨(29428, 37220, 9), 17, 0x70c0503a44d2280d50910⟩,
  ⟨(29428, 37220, 11), 17, 0x6a848034460402b22a0a⟩,
  ⟨(29433, 16687, 4), 17, 0x590d0690e11ac4a2a408⟩,
  ⟨(29433, 16687, 5), 17, 0x23b42b8343002c502a067⟩,
  ⟨(29433, 16687, 8), 17, 0x25120620601899e1625c7⟩,
  ⟨(29568, 4742, 2), 17, 0x121c0d02c67140a782486⟩,
  ⟨(29568, 4742, 6), 17, 0x7682035350d2ac881c124⟩,
  ⟨(29568, 4742, 8), 17, 0x1a8ad2984a1c00a825a6⟩,
  ⟨(29588, 19132, 6), 17, 0x25b6086282d0bd500c541⟩,
  ⟨(29588, 21203, 1), 17, 0x91a1a621c6b021a68242d⟩,
  ⟨(29588, 21203, 3), 17, 0x603510490c4515025144d⟩,
  ⟨(29588, 21203, 5), 17, 0x43c06621d64801102c048⟩,
  ⟨(29588, 21203, 8), 17, 0x21a2b71d89891a443426⟩
]

private theorem aPrefixPointWords140_checked : aPrefixPointWords140.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords141 : List CosetSolutionWord := [
  ⟨(29588, 21203, 9), 17, 0xb01c0b6aca62248d82da3⟩,
  ⟨(29588, 21203, 10), 17, 0x218061a8a80348d49206⟩,
  ⟨(29588, 21203, 11), 17, 0x5380e13140d0412d5112d⟩,
  ⟨(29588, 30403, 0), 17, 0x70410d82c4a1aa02815a3⟩,
  ⟨(29588, 30403, 1), 17, 0xe4b0e13b96c12426504cd⟩,
  ⟨(29588, 30403, 3), 17, 0x80ac3041202310e54346a⟩,
  ⟨(29588, 30403, 5), 16, 0x50da3698102208a82406⟩,
  ⟨(29588, 30403, 7), 17, 0xb2220b82da06952281548⟩,
  ⟨(29588, 30403, 8), 17, 0xe4b0e13b96c1242981d2d⟩,
  ⟨(29588, 30403, 9), 17, 0xe4b0e13b96c12207584cd⟩,
  ⟨(29588, 30403, 10), 17, 0xe4b0e13b96c005104356d⟩,
  ⟨(29588, 31826, 6), 17, 0x10285430ac46134291c009⟩,
  ⟨(29588, 31826, 9), 17, 0x881c898244a1c04819d50⟩,
  ⟨(29588, 31826, 11), 17, 0xd40da4514e0698a150563⟩,
  ⟨(29834, 9928, 0), 17, 0xa68e043812d2b54439606⟩,
  ⟨(29834, 9928, 1), 17, 0x2710cc3bd017a0304b521⟩
]

private theorem aPrefixPointWords141_checked : aPrefixPointWords141.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords142 : List CosetSolutionWord := [
  ⟨(29834, 9928, 3), 17, 0xd5060a1282d1220d490f0⟩,
  ⟨(29834, 9928, 4), 17, 0x10508686c130028300402a⟩,
  ⟨(29834, 9928, 8), 17, 0xd5060a1282d12481410f0⟩,
  ⟨(29834, 9928, 9), 17, 0xd388696c10d01c2d03427⟩,
  ⟨(29834, 9928, 10), 17, 0x279171539217242d44101⟩,
  ⟨(29834, 9928, 11), 16, 0x20ad12c4d2214d49162⟩,
  ⟨(29834, 18261, 0), 17, 0x103916d818ad500b01408a⟩,
  ⟨(29834, 19936, 2), 17, 0xa24050392071ac8130550⟩,
  ⟨(29834, 19936, 4), 17, 0x100156d819a5504f011c8d⟩,
  ⟨(29834, 19936, 5), 17, 0x100156d81a038060a1b487⟩,
  ⟨(29834, 19936, 6), 17, 0xd014cd82da3685a71c08a⟩,
  ⟨(29834, 19936, 7), 17, 0x72344d511aa19881584ed⟩,
  ⟨(29834, 19936, 8), 17, 0x230e00488e90c09059120⟩,
  ⟨(29834, 19936, 9), 17, 0xd014cd82e053854d12890⟩,
  ⟨(29834, 19936, 11), 17, 0xd23545415a45110d540a6⟩,
  ⟨(29834, 25960, 0), 17, 0xd3916d818102280769150⟩
]

private theorem aPrefixPointWords142_checked : aPrefixPointWords142.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords143 : List CosetSolutionWord := [
  ⟨(29834, 31077, 1), 17, 0x7240105120a2a081484f0⟩,
  ⟨(29834, 31077, 4), 17, 0x1010d0d82605806072b48a⟩,
  ⟨(29834, 31077, 5), 17, 0x1010d0d825a3385500288d⟩,
  ⟨(29834, 31077, 6), 17, 0xd10d2d82203504ed01c90⟩,
  ⟨(29834, 31077, 8), 17, 0x102414330e04510d053468⟩,
  ⟨(29834, 31077, 9), 17, 0xd10d2d821a5685aa2c087⟩,
  ⟨(29834, 31077, 10), 17, 0xa2340d391a72a4814054d⟩,
  ⟨(29834, 31077, 11), 17, 0x415a2580eb0b48d49162⟩,
  ⟨(29834, 34077, 0), 17, 0xa815a4389701c14438da8⟩,
  ⟨(29834, 34077, 2), 17, 0x6112e545618ac30334c1⟩,
  ⟨(29834, 34077, 3), 17, 0x10505aa0283001a0d590ed⟩,
  ⟨(29834, 34077, 5), 17, 0x10380ab6c0d011c3014027⟩,
  ⟨(29834, 34077, 6), 17, 0xd500a66c16d1282d1342a⟩,
  ⟨(29834, 34077, 7), 17, 0x8910f3b0c16182d5c161⟩,
  ⟨(29834, 34077, 8), 17, 0x41603315044348a6a480⟩,
  ⟨(29834, 34077, 11), 17, 0x10505aa0283002c81310ed⟩
]

private theorem aPrefixPointWords143_checked : aPrefixPointWords143.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart17 : List CosetSolutionWord :=
  aPrefixPointWords136 ++
  aPrefixPointWords137 ++
  aPrefixPointWords138 ++
  aPrefixPointWords139 ++
  aPrefixPointWords140 ++
  aPrefixPointWords141 ++
  aPrefixPointWords142 ++
  aPrefixPointWords143

theorem aPrefixPointWordsPart17_checked : aPrefixPointWordsPart17.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart17,
    aPrefixPointWords136_checked,
    aPrefixPointWords137_checked,
    aPrefixPointWords138_checked,
    aPrefixPointWords139_checked,
    aPrefixPointWords140_checked,
    aPrefixPointWords141_checked,
    aPrefixPointWords142_checked,
    aPrefixPointWords143_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
