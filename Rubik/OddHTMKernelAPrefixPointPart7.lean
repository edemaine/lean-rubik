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

def aPrefixPointWords56 : List CosetSolutionWord := [
  ⟨(11532, 3696, 2), 17, 0x2829e2891e07a1b023550⟩,
  ⟨(11532, 3696, 4), 16, 0x124500a84d0b55068161⟩,
  ⟨(11532, 3696, 5), 17, 0x33c00611ca80360609e01⟩,
  ⟨(11532, 3696, 6), 17, 0x28a08b7052f3b82d24546⟩,
  ⟨(11532, 3696, 8), 17, 0x251200494e358946684e1⟩,
  ⟨(11532, 3696, 10), 17, 0x24820169c694342b40961⟩,
  ⟨(11532, 3696, 11), 17, 0xd2b46d04086034ad04161⟩,
  ⟨(11532, 10935, 1), 17, 0xa0988a0284a440c430da5⟩,
  ⟨(11532, 10935, 7), 17, 0x62a029299ab298870a850⟩,
  ⟨(11532, 10935, 8), 17, 0x62c1671202938da083406⟩,
  ⟨(11532, 14478, 0), 17, 0x28354f1448f03d048288d⟩,
  ⟨(11532, 14478, 2), 17, 0x2829e2891e07a0905048d⟩,
  ⟨(11532, 20118, 1), 17, 0x5540682a86612e043b601⟩,
  ⟨(11532, 20118, 2), 17, 0x69d8671229785a74b487⟩,
  ⟨(11532, 20118, 3), 17, 0x6a848034460402b21daa⟩,
  ⟨(11532, 20118, 6), 16, 0x34100241023846a68910⟩
]

private theorem aPrefixPointWords56_checked : aPrefixPointWords56.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords57 : List CosetSolutionWord := [
  ⟨(11532, 20118, 7), 16, 0x34ef4c42e330904348a⟩,
  ⟨(11532, 20118, 10), 16, 0x3542401a2302014c0e1⟩,
  ⟨(11532, 20118, 11), 17, 0x6a848034460402b22a07⟩,
  ⟨(11535, 7609, 0), 17, 0x4401445344612da622604⟩,
  ⟨(11535, 7609, 1), 17, 0x44820721c4b12c8b6a5a4⟩,
  ⟨(11535, 7609, 2), 17, 0x440144534461188682204⟩,
  ⟨(11535, 7609, 3), 17, 0x4401aa228461188b22604⟩,
  ⟨(11535, 7609, 4), 17, 0x8116d0a20d1ac4702468⟩,
  ⟨(11535, 7609, 7), 17, 0x4480e43c04b12c8b6a5a4⟩,
  ⟨(11535, 7609, 8), 17, 0xd2b54358ce280cc124088⟩,
  ⟨(11535, 7609, 9), 17, 0x4401aa2284612da622604⟩,
  ⟨(11535, 7609, 10), 17, 0x4401aa228461188682204⟩,
  ⟨(11535, 7609, 11), 17, 0xd1b050038d030daa22e06⟩,
  ⟨(11535, 9918, 5), 16, 0x415aa2a5a612a0581101⟩,
  ⟨(11535, 9918, 6), 16, 0x496072a20b11da569121⟩,
  ⟨(11535, 9918, 8), 16, 0x2a4481a86b2b5612240b⟩
]

private theorem aPrefixPointWords57_checked : aPrefixPointWords57.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords58 : List CosetSolutionWord := [
  ⟨(11535, 12631, 3), 17, 0x330cc44952d00e080adab⟩,
  ⟨(11535, 14993, 0), 17, 0x82da6824e43b16f3c52c⟩,
  ⟨(11535, 21894, 3), 17, 0x54952430ccd1160b0a1a8⟩,
  ⟨(11535, 22488, 0), 17, 0x430944540080260822da4⟩,
  ⟨(11535, 22488, 1), 17, 0x4588e43b4090248982e04⟩,
  ⟨(11535, 22488, 2), 17, 0xd490e581e071208082468⟩,
  ⟨(11535, 22488, 3), 17, 0x430a0a228080208922da4⟩,
  ⟨(11535, 22488, 5), 17, 0x430a0a228080260822da4⟩,
  ⟨(11535, 22488, 6), 17, 0x26913009a0d2a40712ca6⟩,
  ⟨(11535, 22488, 7), 17, 0x4589a721c090248982e04⟩,
  ⟨(11535, 22488, 8), 17, 0xd2b81013130495a722209⟩,
  ⟨(11535, 22488, 10), 17, 0x4309445400802088699a4⟩,
  ⟨(11535, 22488, 11), 17, 0xd1b4e541540815212408b⟩,
  ⟨(11535, 32276, 0), 17, 0x2828d04b5045391153cce⟩,
  ⟨(11535, 34063, 4), 16, 0x58da7199a901e0381161⟩,
  ⟨(11535, 34063, 9), 16, 0x30e0a1ae08029a3690c1⟩
]

private theorem aPrefixPointWords58_checked : aPrefixPointWords58.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords59 : List CosetSolutionWord := [
  ⟨(11535, 34063, 11), 16, 0x1980b29ca81b50121848⟩,
  ⟨(11543, 6622, 1), 17, 0x81982b1a2091a0870a80d⟩,
  ⟨(11543, 6622, 7), 17, 0xa0a08a1280a3350441603⟩,
  ⟨(11543, 6622, 11), 17, 0x81b5270182b396026c048⟩,
  ⟨(11543, 31639, 1), 16, 0x140ec5b83143c8d3408a⟩,
  ⟨(11543, 31639, 2), 17, 0x28280614008005a15b4e1⟩,
  ⟨(11543, 31639, 3), 17, 0x281c490404b0342622a07⟩,
  ⟨(11543, 31639, 4), 16, 0x434c2234c0384aa800cd⟩,
  ⟨(11543, 31639, 7), 17, 0x3534a61a8a8025a43b601⟩,
  ⟨(11543, 31639, 8), 17, 0x281c490404b0342621daa⟩,
  ⟨(11543, 31639, 10), 17, 0x281de8891cb606075c087⟩,
  ⟨(11543, 32287, 0), 17, 0x6c14c0388c130c46a890⟩,
  ⟨(11543, 32287, 10), 17, 0x6a980711826188d50490⟩,
  ⟨(11543, 35761, 0), 17, 0x53202611c0641046a830⟩,
  ⟨(11543, 35761, 2), 17, 0x589a181cab3402930121⟩,
  ⟨(11543, 35761, 4), 17, 0x718898856c3c43023948⟩
]

private theorem aPrefixPointWords59_checked : aPrefixPointWords59.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords60 : List CosetSolutionWord := [
  ⟨(11543, 35761, 6), 16, 0x2c0d0a8100c14d80921⟩,
  ⟨(11543, 35761, 7), 17, 0x968cc34c0a62c02882889⟩,
  ⟨(11543, 35761, 8), 17, 0x101c0b0134881407013521⟩,
  ⟨(11543, 35761, 9), 17, 0x53b44801c661360809da1⟩,
  ⟨(11543, 35761, 10), 17, 0x6a98071182619b02414d⟩,
  ⟨(11543, 35761, 11), 17, 0x511a258ce548148804e1⟩,
  ⟨(11551, 13064, 0), 16, 0x4152d01c2812c674c0c1⟩,
  ⟨(11551, 13064, 2), 17, 0x82a5a03850258cc4340c9⟩,
  ⟨(11551, 13064, 4), 17, 0x10121aa2986a0400d53606⟩,
  ⟨(11551, 13064, 7), 17, 0x340545390ca10d2d38501⟩,
  ⟨(11551, 35661, 2), 17, 0x348540391602a42724121⟩,
  ⟨(11551, 35661, 3), 17, 0x4541a0808eb8344b0a006⟩,
  ⟨(11551, 35661, 5), 17, 0xf2444c0bd645bc278188b⟩,
  ⟨(11632, 13043, 1), 17, 0x53a42a01c8b10d0d51124⟩,
  ⟨(11632, 13043, 2), 16, 0x11831334c18a9c44410c⟩,
  ⟨(11632, 13043, 7), 17, 0xf43d513b4e1699a178d6d⟩
]

private theorem aPrefixPointWords60_checked : aPrefixPointWords60.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords61 : List CosetSolutionWord := [
  ⟨(11632, 13043, 8), 17, 0x2804c1311a62ac702a4ad⟩,
  ⟨(11632, 13043, 10), 17, 0x53a42a01c8b10d70384c4⟩,
  ⟨(11632, 13043, 11), 17, 0x219cb02ac471b40a821a6⟩,
  ⟨(11632, 30616, 1), 17, 0xd5b4445912d11c472188b⟩,
  ⟨(11632, 30616, 5), 17, 0x1781a288d421a5a609a01⟩,
  ⟨(11632, 30616, 9), 17, 0x28048f5bc314bd3022429⟩,
  ⟨(11632, 30616, 11), 17, 0x540545390c02a60781124⟩,
  ⟨(11887, 4389, 5), 17, 0x6848c4b02e5b16d22c2b⟩,
  ⟨(11887, 4389, 7), 17, 0x104c0044917001c0722089⟩,
  ⟨(11887, 4389, 8), 17, 0x3310e35050312da769164⟩,
  ⟨(11887, 4389, 9), 17, 0x160a007154502e080a1a1⟩,
  ⟨(11887, 27248, 1), 17, 0x711502800cd299b00a209⟩,
  ⟨(11887, 27248, 2), 17, 0x33ac2a11c890152d38504⟩,
  ⟨(11887, 27248, 7), 17, 0x33ac2a11c89014d051164⟩,
  ⟨(11887, 27248, 8), 17, 0x29c6d1a4072c04a69a08⟩,
  ⟨(11887, 27248, 10), 16, 0x202e4410172a24334cf⟩
]

private theorem aPrefixPointWords61_checked : aPrefixPointWords61.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords62 : List CosetSolutionWord := [
  ⟨(11887, 27248, 11), 17, 0x711502800cd299b00a428⟩,
  ⟨(12016, 3664, 3), 17, 0x453602680e96c00909848⟩,
  ⟨(12016, 3664, 9), 17, 0xc2380f0b1244b0276a089⟩,
  ⟨(12016, 3664, 10), 17, 0x5590e25052312c2723561⟩,
  ⟨(12016, 27131, 0), 16, 0x30d7011c26024a75b501⟩,
  ⟨(12016, 27131, 1), 17, 0x5305433910a01570384c1⟩,
  ⟨(12016, 27131, 6), 17, 0xd01a0a1a0aa1345053608⟩,
  ⟨(12016, 27131, 10), 17, 0x61ae02384c0495044350b⟩,
  ⟨(12312, 1441, 0), 16, 0x5090550cc2681a15094d⟩,
  ⟨(12312, 1441, 1), 17, 0x611ca70194481d4550d42⟩,
  ⟨(12312, 1441, 4), 17, 0xd5116d591013020481c07⟩,
  ⟨(12312, 1441, 5), 17, 0x222830518901a0ad12c07⟩,
  ⟨(12312, 3697, 5), 17, 0x405a18243040d6238123⟩,
  ⟨(12312, 3697, 7), 17, 0x4334a929a0348e013a9a1⟩,
  ⟨(12312, 3697, 8), 17, 0x619890298290120121941⟩,
  ⟨(12312, 3697, 9), 17, 0x4334a929a0348e01810ea⟩
]

private theorem aPrefixPointWords62_checked : aPrefixPointWords62.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords63 : List CosetSolutionWord := [
  ⟨(12312, 14478, 0), 17, 0x62a0103953058d7038524⟩,
  ⟨(12312, 14478, 3), 16, 0x42da0484e330ce21b4b0⟩,
  ⟨(12312, 14478, 4), 17, 0x85b4460a8a92a80568db0⟩,
  ⟨(12312, 14478, 8), 17, 0x1058d216810d3c0e449603⟩,
  ⟨(12312, 14478, 10), 17, 0x980cd0482062ac8b69830⟩,
  ⟨(12312, 33751, 2), 17, 0x6540cd0a46980603384a6⟩,
  ⟨(12312, 33751, 4), 17, 0x4334882b406685a448563⟩,
  ⟨(12312, 33751, 5), 17, 0x34140315416a5a71a446⟩,
  ⟨(12312, 33751, 7), 17, 0x87ad801ada12c0e03b011⟩,
  ⟨(12312, 33751, 8), 17, 0x442c461a068111a26c105⟩,
  ⟨(12312, 33751, 9), 17, 0x4114e4bce1485aa89988⟩,
  ⟨(12312, 33751, 11), 17, 0x34140594ed5b42a1a046⟩,
  ⟨(12312, 37975, 2), 17, 0x405514395022c8762de8⟩,
  ⟨(12312, 37975, 3), 17, 0x24c121340461a8a812488⟩,
  ⟨(12332, 30041, 0), 17, 0x100208909cad42da43a423⟩,
  ⟨(12332, 30041, 2), 16, 0x684e3821435060069ca6⟩
]

private theorem aPrefixPointWords63_checked : aPrefixPointWords63.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart7 : List CosetSolutionWord :=
  aPrefixPointWords56 ++
  aPrefixPointWords57 ++
  aPrefixPointWords58 ++
  aPrefixPointWords59 ++
  aPrefixPointWords60 ++
  aPrefixPointWords61 ++
  aPrefixPointWords62 ++
  aPrefixPointWords63

theorem aPrefixPointWordsPart7_checked : aPrefixPointWordsPart7.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart7,
    aPrefixPointWords56_checked,
    aPrefixPointWords57_checked,
    aPrefixPointWords58_checked,
    aPrefixPointWords59_checked,
    aPrefixPointWords60_checked,
    aPrefixPointWords61_checked,
    aPrefixPointWords62_checked,
    aPrefixPointWords63_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
