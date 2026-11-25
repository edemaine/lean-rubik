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

def ahPrefixRepairWords40 : List CosetSolutionWord := [
  ⟨(26226, 13367, 3), 18, 0xc0688c05116181e0459170⟩,
  ⟨(26226, 13367, 4), 18, 0x1035150081c2b0a424699a7⟩,
  ⟨(26226, 13367, 5), 18, 0x1035150081c266a5b022da7⟩,
  ⟨(26226, 13367, 7), 18, 0xc0688c03856182a04334d0⟩,
  ⟨(26226, 13367, 8), 18, 0x10351500828868202481a0a⟩,
  ⟨(26226, 13367, 11), 18, 0xc0688c03856181da159170⟩,
  ⟨(26226, 18154, 0), 18, 0xc550cc26a889219b02260a⟩,
  ⟨(26226, 18154, 1), 18, 0x2749140684860a5b048504⟩,
  ⟨(26226, 18154, 3), 18, 0xc550cc269c29099b00a5a7⟩,
  ⟨(26226, 18154, 4), 18, 0xc550cc26a8886adb00a5a7⟩,
  ⟨(26226, 18154, 5), 18, 0x102801023850d2282d4b510⟩,
  ⟨(26226, 18154, 8), 18, 0xc0688c03b42b21a080b490⟩,
  ⟨(26226, 18154, 10), 18, 0x2b015a56a1a722c88805a8⟩,
  ⟨(26226, 18154, 11), 18, 0xc550cc26a888698246a1a7⟩,
  ⟨(26226, 34452, 1), 18, 0x27584e081890406015b504⟩,
  ⟨(26226, 34452, 3), 18, 0x27584e06ada8691a623501⟩,
]

private theorem ahPrefixRepairWords40_checked :
    ahPrefixRepairWords40.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords41 : List CosetSolutionWord := [
  ⟨(26226, 34452, 8), 18, 0x27484e2824876ae060c026⟩,
  ⟨(26226, 34452, 10), 18, 0x27584e0698882408b23501⟩,
  ⟨(26226, 35835, 2), 18, 0x102695230c0886ada6829a1⟩,
  ⟨(26226, 35835, 3), 18, 0x27584e06a02a69a0824088⟩,
  ⟨(26226, 35835, 7), 18, 0x27584e069a070a48924088⟩,
  ⟨(26226, 35835, 11), 18, 0x27584e06ac8a6a60824088⟩,
  ⟨(26520, 7267, 3), 18, 0x102695250ae08690c13c087⟩,
  ⟨(26520, 7267, 7), 18, 0x1026952509828241613c087⟩,
  ⟨(26520, 18147, 0), 18, 0xc0688c22288d34170099aa⟩,
  ⟨(26570, 4731, 0), 18, 0x2d01c4724070341a922a05⟩,
  ⟨(26570, 4731, 1), 18, 0x2910e036a028240f043570⟩,
  ⟨(26570, 4731, 6), 18, 0x2910e036a5a90b4ed484d0⟩,
  ⟨(26570, 4731, 7), 18, 0x2910e036a029805444b570⟩,
  ⟨(26570, 9730, 2), 18, 0xc0688c23c02b0b4d03adaa⟩,
  ⟨(26570, 9730, 5), 18, 0xc0688c232c90305a682607⟩,
  ⟨(26570, 9730, 6), 18, 0xc0688c23c02b0b4d041109⟩,
]

private theorem ahPrefixRepairWords41_checked :
    ahPrefixRepairWords41.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords42 : List CosetSolutionWord := [
  ⟨(26572, 32300, 1), 18, 0xc550cc244170434c181e09⟩,
  ⟨(26572, 32300, 4), 18, 0xc550cc2485614c16d09c28⟩,
  ⟨(26572, 32300, 11), 18, 0xc550cc244170490cd09c28⟩,
  ⟨(26572, 35781, 1), 18, 0x10280100685a75c16154026⟩,
  ⟨(26572, 35781, 3), 18, 0x10280100685a80a42781dab⟩,
  ⟨(26572, 35781, 6), 18, 0x10269523411216a207821a9⟩,
  ⟨(26572, 35781, 8), 18, 0x10280100685a96a5aa21c26⟩,
  ⟨(26577, 29440, 0), 17, 0x1484e0684cd5911059141⟩,
  ⟨(26577, 29440, 1), 17, 0x1484e0685613111059141⟩,
  ⟨(26577, 29440, 3), 18, 0x103381036850d304e43b521⟩,
  ⟨(26577, 29440, 4), 17, 0x1484e0684cd34101304e1⟩,
  ⟨(26577, 29440, 8), 18, 0xc0688c2585305c1216ac8d⟩,
  ⟨(26577, 33472, 0), 17, 0x4310e06850143564490e1⟩,
  ⟨(26577, 33472, 4), 17, 0x4310e068501434d0410e1⟩,
  ⟨(26580, 7369, 0), 18, 0x486860b2a8a6699aa6adb0⟩,
  ⟨(26580, 7369, 3), 18, 0x4d09c4d1242b6a42769141⟩,
]

private theorem ahPrefixRepairWords42_checked :
    ahPrefixRepairWords42.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords43 : List CosetSolutionWord := [
  ⟨(26580, 7369, 4), 18, 0x7240a72b4e44b6016a1a8⟩,
  ⟨(26580, 7369, 5), 18, 0x4d09c4d1220b0a02a68544⟩,
  ⟨(26580, 7369, 6), 18, 0x7240a72b4e4404900a5a8⟩,
  ⟨(26580, 7369, 7), 18, 0x4d09c4d122066a42a804e1⟩,
  ⟨(26580, 7369, 8), 18, 0x7240a72b4e4404900a029⟩,
  ⟨(26580, 18390, 1), 18, 0x205511a30a9a05903022208⟩,
  ⟨(26580, 18390, 5), 18, 0x1a3385a369c680b4cd58490⟩,
  ⟨(26580, 18390, 11), 18, 0x2a0348a140490b50d24026⟩,
  ⟨(26580, 23718, 2), 18, 0x142324085820138d413c008⟩,
  ⟨(26580, 23718, 6), 18, 0xad21c4809c6d3c10d0a430⟩,
  ⟨(26580, 23718, 7), 17, 0x64960240d700154053560⟩,
  ⟨(26586, 20366, 0), 18, 0x880a8a700cc14914d5b52d⟩,
  ⟨(26586, 20366, 5), 18, 0x10240122581014b50d2202d⟩,
  ⟨(26586, 20366, 6), 18, 0x103360969c70140e3695a0⟩,
  ⟨(26586, 20366, 8), 18, 0x880a8a700cc1311504352d⟩,
  ⟨(26586, 20366, 10), 18, 0x880a8a700cc1311504910d⟩,
]

private theorem ahPrefixRepairWords43_checked :
    ahPrefixRepairWords43.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords44 : List CosetSolutionWord := [
  ⟨(26586, 20366, 11), 18, 0x10240122581014052d2202d⟩,
  ⟨(26586, 22411, 4), 18, 0x46234ed4c0e4495a35414d⟩,
  ⟨(26586, 22411, 6), 18, 0x1a70242433404505a068540⟩,
  ⟨(26610, 2256, 4), 18, 0x1035150248504391016a830⟩,
  ⟨(26610, 2256, 5), 18, 0x10351502440d05360b0b550⟩,
  ⟨(26610, 2256, 6), 18, 0x10351502440d03b60b240f0⟩,
  ⟨(26610, 2256, 7), 18, 0x10351502485045050481c30⟩,
  ⟨(26610, 2256, 10), 18, 0x10351502441245050481c30⟩,
  ⟨(27240, 30841, 0), 18, 0x102695250b6090a08681c2a⟩,
  ⟨(27452, 30486, 0), 18, 0xc5388c53350181e0724130⟩,
  ⟨(27690, 30600, 1), 18, 0x24489a0488ed23521329a8⟩,
  ⟨(27690, 30600, 2), 18, 0x10338103485a1340cd30561⟩,
  ⟨(27690, 30600, 5), 18, 0x8610da5699ab82829684c4⟩,
  ⟨(27690, 30600, 6), 18, 0x8610da5699a882886684c4⟩,
  ⟨(27690, 30600, 9), 18, 0x8610da5699a90aa0623564⟩,
  ⟨(27980, 3630, 2), 18, 0x2749140821a60b4ed34121⟩,
]

private theorem ahPrefixRepairWords44_checked :
    ahPrefixRepairWords44.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords45 : List CosetSolutionWord := [
  ⟨(27980, 3630, 7), 18, 0x2b015a3699a881c8b69121⟩,
  ⟨(28034, 20948, 3), 18, 0x102801024b4243c164811a8⟩,
  ⟨(28036, 37969, 5), 18, 0x27584e04402682429810ed⟩,
  ⟨(28041, 4408, 8), 18, 0xc0688c2440c12414169d21⟩,
  ⟨(28044, 24913, 6), 18, 0x27484e0334286ac2b690f0⟩,
  ⟨(28055, 35776, 8), 18, 0x27491425c0280988b804f0⟩,
  ⟨(29428, 738, 1), 18, 0x1a1644ac884ea1345012980⟩,
  ⟨(29428, 738, 7), 18, 0x121590c169c87034e3819a7⟩,
  ⟨(29428, 34552, 4), 18, 0x101481b0595a36a82a8286b⟩,
  ⟨(29428, 34552, 8), 18, 0x2b1b54082da3391455404b⟩,
  ⟨(29428, 34552, 10), 18, 0x10338105405aa6c0896a030⟩,
  ⟨(29428, 34552, 11), 18, 0x1009c6b21c613c10a819a4⟩,
  ⟨(29428, 36596, 0), 18, 0x1b0580e258cca81104685a8⟩,
  ⟨(29428, 36596, 8), 18, 0x1b0580e258d0d09944685a8⟩,
  ⟨(29428, 37220, 8), 18, 0x103381055b42d0b5218208d⟩,
  ⟨(29433, 16687, 3), 18, 0xc550cc2440888202821827⟩,
]

private theorem ahPrefixRepairWords45_checked :
    ahPrefixRepairWords45.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords46 : List CosetSolutionWord := [
  ⟨(29568, 9739, 0), 18, 0xc080d6309a018056169941⟩,
  ⟨(29568, 9739, 2), 18, 0xc550cc0385a1310e922c2d⟩,
  ⟨(29568, 9739, 10), 18, 0xc0688c2221a16a9ab2188d⟩,
  ⟨(29588, 21203, 4), 18, 0x88505408220921c8d484cd⟩,
  ⟨(29588, 31826, 0), 18, 0xc5388c381c866a1a96a089⟩,
  ⟨(29834, 9928, 5), 18, 0x102695256850d34089690e1⟩,
  ⟨(29834, 9928, 6), 18, 0x2759142698280916d540d0⟩,
  ⟨(29834, 19936, 0), 18, 0xc080d630a606805a14b4e4⟩,
  ⟨(29834, 19936, 1), 18, 0x27584e26ac903349048530⟩,
  ⟨(29834, 19936, 3), 18, 0x8d1288a6954d51881584ed⟩,
  ⟨(29834, 19936, 10), 18, 0xc080d630a60b2403044144⟩,
  ⟨(29834, 31077, 0), 18, 0x102695250ada8686015c0e4⟩,
  ⟨(29834, 31077, 2), 18, 0x102695250ada92342d33544⟩,
  ⟨(29834, 31077, 3), 18, 0x1a4680e451da23a481310ed⟩,
  ⟨(29834, 31077, 7), 18, 0x27484e08248d4408d5856d⟩,
  ⟨(29834, 34077, 4), 18, 0x27591402242433521534cd⟩,
]

private theorem ahPrefixRepairWords46_checked :
    ahPrefixRepairWords46.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords47 : List CosetSolutionWord := [
  ⟨(29834, 34077, 9), 18, 0xc080d650c0e4490cd22c8a⟩,
  ⟨(29850, 14993, 1), 17, 0x1484e06ae086c1244c024⟩,
  ⟨(29850, 14993, 10), 17, 0x1484e06ae09091044c024⟩,
  ⟨(29850, 32276, 2), 17, 0x1584e2825ab090c45b424⟩,
  ⟨(29850, 32276, 7), 17, 0x1584e2825a66c1645b424⟩,
  ⟨(30120, 14669, 0), 18, 0x1033810569c8881a0b8188b⟩,
  ⟨(30120, 17912, 6), 18, 0x8650542699ab21c9058510⟩,
  ⟨(30140, 33900, 0), 18, 0x102695250a1a16852182141⟩,
  ⟨(30140, 33900, 2), 18, 0xc5388c33052d2242b6a424⟩,
  ⟨(30140, 33900, 10), 18, 0x1035150238601410eb22430⟩,
  ⟨(30498, 12794, 3), 18, 0x88505408220869da14c170⟩,
  ⟨(30498, 12794, 4), 18, 0x27491406a02b09c2d5c170⟩,
  ⟨(30498, 12794, 5), 18, 0x88505408220921c8d44170⟩,
  ⟨(30503, 24217, 11), 18, 0xc0688c241104441243342a⟩,
  ⟨(30503, 29833, 6), 18, 0x27491403342a225a92182d⟩,
  ⟨(30503, 29833, 8), 18, 0xc080d63410d03c03022e01⟩,
]

private theorem ahPrefixRepairWords47_checked :
    ahPrefixRepairWords47.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWordsPart5 : List CosetSolutionWord :=
  ahPrefixRepairWords40 ++
  ahPrefixRepairWords41 ++
  ahPrefixRepairWords42 ++
  ahPrefixRepairWords43 ++
  ahPrefixRepairWords44 ++
  ahPrefixRepairWords45 ++
  ahPrefixRepairWords46 ++
  ahPrefixRepairWords47

theorem ahPrefixRepairWordsPart5_checked : ahPrefixRepairWordsPart5.all (CosetSolutionWord.check [7, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, ahPrefixRepairWordsPart5,
    ahPrefixRepairWords40_checked,
    ahPrefixRepairWords41_checked,
    ahPrefixRepairWords42_checked,
    ahPrefixRepairWords43_checked,
    ahPrefixRepairWords44_checked,
    ahPrefixRepairWords45_checked,
    ahPrefixRepairWords46_checked,
    ahPrefixRepairWords47_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
