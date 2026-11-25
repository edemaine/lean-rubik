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

def aPrefixPointWords24 : List CosetSolutionWord := [
  ⟨(5171, 9337, 3), 17, 0x9225a23960b0acb05c024⟩,
  ⟨(5171, 9337, 7), 17, 0x101346901c0a1b4866a1b0⟩,
  ⟨(5171, 13265, 3), 17, 0x4401aa2284612dab6a204⟩,
  ⟨(5171, 27044, 3), 17, 0x430a0a2280802609819a4⟩,
  ⟨(5171, 39792, 0), 17, 0x10416030414240c4b234e3⟩,
  ⟨(5171, 39792, 1), 17, 0xd040ab11c4a2c088819b0⟩,
  ⟨(5171, 39792, 3), 17, 0x6219a050e080a07044024⟩,
  ⟨(5171, 39792, 10), 17, 0x10034a6128472b4896adb0⟩,
  ⟨(5171, 39793, 3), 17, 0x4852d4846b0354138905⟩,
  ⟨(5172, 1460, 2), 17, 0x590c13860d12c6a024a8⟩,
  ⟨(5172, 1460, 3), 17, 0x24354040d4182e072ac49⟩,
  ⟨(5172, 1460, 10), 17, 0x340cd540817adca8a589⟩,
  ⟨(5172, 1460, 11), 17, 0x2385a6205a4619c48a5e7⟩,
  ⟨(5175, 9912, 1), 17, 0x1058da3040e04140928200⟩,
  ⟨(5175, 9912, 10), 17, 0xd30e030354049408281a0⟩,
  ⟨(5175, 13268, 2), 17, 0x2692066ac8d5b16e2312c⟩
]

private theorem aPrefixPointWords24_checked : aPrefixPointWords24.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords25 : List CosetSolutionWord := [
  ⟨(5175, 13268, 3), 17, 0x4410d228c2401a23104d⟩,
  ⟨(5175, 13268, 5), 17, 0x9821454160030924311b0⟩,
  ⟨(5175, 13268, 6), 17, 0x86a4e5495a0589045920d⟩,
  ⟨(5175, 13268, 7), 17, 0x26920b0ada13316e2312c⟩,
  ⟨(5175, 13268, 8), 17, 0x26920b0988d5b16e2312c⟩,
  ⟨(5175, 27041, 1), 17, 0x692096a08d4390c238ce⟩,
  ⟨(5175, 27041, 3), 17, 0x25c16d21d20589a04900d⟩,
  ⟨(5175, 27041, 4), 17, 0x682ce358e02480c4491b0⟩,
  ⟨(5175, 27041, 9), 17, 0xb6994330da2401644120d⟩,
  ⟨(5175, 27041, 10), 17, 0x692080a1a14b90c238ce⟩,
  ⟨(5175, 27041, 11), 17, 0x692080a48d4390c238ce⟩,
  ⟨(5175, 34057, 2), 17, 0x10415a51414258c4618a02⟩,
  ⟨(5175, 34057, 7), 17, 0xd49605134e230c4b189a2⟩,
  ⟨(5183, 10097, 2), 17, 0x25b5703b481719e762228⟩,
  ⟨(5183, 10097, 3), 17, 0x34142315416a5a71a40b⟩,
  ⟨(5183, 10097, 8), 17, 0x38608206047a22472d87⟩
]

private theorem aPrefixPointWords25_checked : aPrefixPointWords25.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords26 : List CosetSolutionWord := [
  ⟨(5183, 10097, 10), 17, 0x2310cd53481719e762228⟩,
  ⟨(5191, 9504, 0), 17, 0x35094148c4d141613b4c1⟩,
  ⟨(5191, 9504, 3), 17, 0x35094148c4d1410454121⟩,
  ⟨(5191, 9504, 5), 17, 0x35094148c4d1413050501⟩,
  ⟨(5191, 9504, 6), 17, 0x35094148c4d140cd39161⟩,
  ⟨(5191, 9504, 7), 17, 0x22244929c6b1348d31208⟩,
  ⟨(5191, 9504, 8), 17, 0x4781a288ce5021a6819a4⟩,
  ⟨(5191, 9504, 10), 17, 0xd040ad48e01311416a069⟩,
  ⟨(5191, 12338, 0), 17, 0xc339415310e0182748501⟩,
  ⟨(5191, 12338, 1), 17, 0x9819a922cf01c0462b448⟩,
  ⟨(5191, 12338, 2), 17, 0xc339415310e01d2d30501⟩,
  ⟨(5191, 12338, 3), 17, 0xc339415310e0182b21941⟩,
  ⟨(5191, 12338, 5), 17, 0x6141446c0e54956d34121⟩,
  ⟨(5191, 12338, 8), 17, 0xc339415310e01d2d5c121⟩,
  ⟨(5191, 12338, 9), 17, 0xd40140684cd111300a026⟩,
  ⟨(5191, 14573, 4), 17, 0x4360613430388e1540aa⟩
]

private theorem aPrefixPointWords26_checked : aPrefixPointWords26.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords27 : List CosetSolutionWord := [
  ⟨(5191, 14573, 5), 17, 0x336066120a091c4690ef⟩,
  ⟨(5191, 14573, 6), 17, 0x3360662890244243b48f⟩,
  ⟨(5191, 14573, 9), 17, 0x4360603430515415406a⟩,
  ⟨(5191, 36356, 1), 17, 0x30589219e14394e3c151⟩,
  ⟨(5191, 36356, 5), 16, 0x6a0490b44d440290956d⟩,
  ⟨(5272, 8785, 2), 17, 0x22068028461b42d33428⟩,
  ⟨(5272, 8785, 3), 17, 0x5388e448c4d1410454121⟩,
  ⟨(5272, 12317, 0), 17, 0xa040061a84d1914d3adab⟩,
  ⟨(5272, 12317, 2), 17, 0xa040061a84d1914d32826⟩,
  ⟨(5272, 12317, 3), 17, 0xa040061a84d190cb22426⟩,
  ⟨(5272, 12317, 4), 17, 0xa040061a84d1a9a70adab⟩,
  ⟨(5272, 12317, 9), 17, 0xa040061a84d1914d4110a⟩,
  ⟨(5272, 13850, 0), 17, 0x23360671c8d385ea0c02e⟩,
  ⟨(5272, 13850, 5), 17, 0x24360613430388e1540aa⟩,
  ⟨(5272, 13850, 6), 17, 0x24360603430515415406a⟩,
  ⟨(5272, 13850, 9), 17, 0x23360662890244243b48f⟩
]

private theorem aPrefixPointWords27_checked : aPrefixPointWords27.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords28 : List CosetSolutionWord := [
  ⟨(5272, 13850, 10), 17, 0x24848b13430388e1540aa⟩,
  ⟨(5455, 22202, 0), 16, 0x509a24154080d503a609⟩,
  ⟨(5455, 22202, 3), 16, 0x509a24154080d0922c28⟩,
  ⟨(5455, 22202, 5), 16, 0x509a24154080d50310ca⟩,
  ⟨(5455, 22202, 6), 17, 0xa134482a81019da8510ca⟩,
  ⟨(5455, 22202, 10), 16, 0x509a24154080d5042828⟩,
  ⟨(5455, 37133, 0), 17, 0x336085302d21e2769c8f⟩,
  ⟨(5455, 37133, 2), 17, 0x584890402d380e15346a⟩,
  ⟨(5455, 37133, 4), 17, 0x336081402d50d41534aa⟩,
  ⟨(5455, 37133, 5), 17, 0x43608891a7091c16854e⟩,
  ⟨(5455, 37133, 9), 17, 0x336080402d380e15346a⟩,
  ⟨(5455, 39864, 3), 17, 0x3380e459410034c453561⟩,
  ⟨(5455, 39864, 10), 17, 0x2218a6128082c03044026⟩,
  ⟨(5608, 19241, 7), 17, 0x2405eb22181345513b54e⟩,
  ⟨(5608, 19241, 9), 16, 0x8180b0c0103342b08d30⟩,
  ⟨(5608, 22085, 0), 17, 0xf4454153cd112027584c1⟩
]

private theorem aPrefixPointWords28_checked : aPrefixPointWords28.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords29 : List CosetSolutionWord := [
  ⟨(5608, 22085, 3), 17, 0xf4454153cd111944484c1⟩,
  ⟨(5608, 22085, 5), 17, 0x1030942805100116d09828⟩,
  ⟨(5608, 22085, 7), 17, 0xb6a20b224ed2b4081c006⟩,
  ⟨(5608, 22085, 9), 17, 0x803544834e358d3043561⟩,
  ⟨(5608, 22085, 10), 17, 0xf4454153cd111d70404c1⟩,
  ⟨(5608, 22085, 11), 17, 0xf4454153cd111d704b561⟩,
  ⟨(5608, 32090, 4), 17, 0x243608891a7091c16854e⟩,
  ⟨(5608, 32090, 5), 17, 0x2336081402d50d41534aa⟩,
  ⟨(5608, 32090, 6), 17, 0x2336080402d380e15346a⟩,
  ⟨(5608, 32090, 9), 17, 0x2336080a9c7811ca81c2c⟩,
  ⟨(5608, 34105, 0), 17, 0x55014159410035213c101⟩,
  ⟨(5608, 34105, 1), 17, 0x22c0b19ca904090411a6⟩,
  ⟨(5608, 34105, 2), 17, 0x1013470595a141141818ab⟩,
  ⟨(5608, 34105, 3), 17, 0x55014159410034c453561⟩,
  ⟨(5608, 34105, 4), 17, 0x550141594100351039121⟩,
  ⟨(5608, 34105, 9), 17, 0x550141594100356d504c1⟩
]

private theorem aPrefixPointWords29_checked : aPrefixPointWords29.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords30 : List CosetSolutionWord := [
  ⟨(5608, 34105, 11), 17, 0x81a60b22866020866a5a1⟩,
  ⟨(5887, 1461, 0), 17, 0x90c1503088b809a2515a8⟩,
  ⟨(5887, 1461, 2), 17, 0x24c110311e6729887a029⟩,
  ⟨(5887, 1461, 11), 17, 0x391a8205a1721817ae27⟩,
  ⟨(5887, 10097, 2), 17, 0xa340cd0a46980603384ab⟩,
  ⟨(5887, 10097, 5), 17, 0x34140315416a5a71a44b⟩,
  ⟨(5887, 10097, 7), 17, 0x5685c51360a2bc0a1b007⟩,
  ⟨(5887, 17574, 1), 17, 0x53c04901c4b19a0153604⟩,
  ⟨(5887, 17574, 2), 17, 0x22a2d1448f045ab2354d⟩,
  ⟨(5887, 17574, 10), 17, 0x22354530da540e045c0e4⟩,
  ⟨(5887, 18391, 0), 17, 0x4629e9885c8806243b4e2⟩,
  ⟨(5887, 18391, 8), 17, 0xb1ac8d2ac281342a6ae04⟩,
  ⟨(5887, 18391, 9), 17, 0x28ac298ae272302a62e04⟩,
  ⟨(5887, 18391, 11), 17, 0x889a003ac300b8ed0b90d⟩,
  ⟨(5896, 1456, 0), 17, 0x60c0f048088801a038dab⟩,
  ⟨(5896, 1456, 1), 17, 0x341704922961dcb8ac26⟩
]

private theorem aPrefixPointWords30_checked : aPrefixPointWords30.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords31 : List CosetSolutionWord := [
  ⟨(5896, 1456, 8), 17, 0x2391a8205a1721817ae27⟩,
  ⟨(5896, 10100, 1), 17, 0x74c12d098a68060550468⟩,
  ⟨(5896, 10100, 4), 17, 0x24c0e248ce1699aa29808⟩,
  ⟨(5896, 10100, 10), 17, 0x368583036071c4472b84a⟩,
  ⟨(5896, 17575, 1), 17, 0x221ded03c9113da8234ed⟩,
  ⟨(5896, 17575, 2), 17, 0x354006128082a6013b604⟩,
  ⟨(5896, 17575, 7), 17, 0x234e3495a35960444144⟩,
  ⟨(5896, 18390, 0), 17, 0x471e267858b805e453540⟩,
  ⟨(5896, 18390, 6), 17, 0x7a0267a1ea2382772204⟩,
  ⟨(5896, 18390, 8), 17, 0xb7a602520300bd500bd6d⟩,
  ⟨(5896, 18390, 11), 17, 0x82a08d1a02b034276a204⟩,
  ⟨(6607, 9913, 4), 17, 0x40c1445017012c804346b⟩,
  ⟨(6607, 9913, 5), 17, 0x1984a2340b6a1a908d01⟩,
  ⟨(6607, 9913, 6), 17, 0x1ac47240068260808d21⟩,
  ⟨(6607, 9913, 9), 17, 0x40b4e4380cd118804c066⟩,
  ⟨(6607, 9913, 11), 17, 0xd39102434681a85001570⟩
]

private theorem aPrefixPointWords31_checked : aPrefixPointWords31.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart3 : List CosetSolutionWord :=
  aPrefixPointWords24 ++
  aPrefixPointWords25 ++
  aPrefixPointWords26 ++
  aPrefixPointWords27 ++
  aPrefixPointWords28 ++
  aPrefixPointWords29 ++
  aPrefixPointWords30 ++
  aPrefixPointWords31

theorem aPrefixPointWordsPart3_checked : aPrefixPointWordsPart3.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart3,
    aPrefixPointWords24_checked,
    aPrefixPointWords25_checked,
    aPrefixPointWords26_checked,
    aPrefixPointWords27_checked,
    aPrefixPointWords28_checked,
    aPrefixPointWords29_checked,
    aPrefixPointWords30_checked,
    aPrefixPointWords31_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
