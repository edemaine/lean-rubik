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

def amPrefixRepairWords56 : List CosetSolutionWord := [
  ⟨(36479, 849, 4), 18, 0x1a2801c0334cd5920444161⟩,
  ⟨(36479, 849, 7), 18, 0x1a2801c0584c15b48d4c161⟩,
  ⟨(36479, 849, 11), 17, 0x368e02395a4688ee22850⟩,
  ⟨(36479, 6503, 0), 18, 0x2f0c0f15442f200f1544a2⟩,
  ⟨(37094, 28161, 1), 18, 0x1ca2a20821d636a0296982d⟩,
  ⟨(37094, 28161, 10), 18, 0x2c5c4487ada15360809890⟩,
  ⟨(37099, 4607, 5), 17, 0x6134a9615614c08b234e1⟩,
  ⟨(37099, 4607, 9), 17, 0x6134a9614cd4408b234e1⟩,
  ⟨(37099, 4607, 11), 17, 0x6134a961561411a6234e1⟩,
  ⟨(37127, 3645, 1), 18, 0x1c01c0c58186b2340550905⟩,
  ⟨(37127, 3645, 3), 17, 0x8098221da682c300c161⟩,
  ⟨(37140, 20587, 9), 17, 0x80980491a6090ed310e4⟩,
  ⟨(37140, 32371, 10), 18, 0x1c151601828696c12450607⟩,
  ⟨(37208, 12532, 7), 18, 0x1c802846681103402880550⟩,
  ⟨(37208, 12532, 11), 18, 0x1c802846681105920980550⟩,
  ⟨(37208, 12551, 2), 18, 0x1a2801c23120122607091a6⟩,
]

private theorem amPrefixRepairWords56_checked :
    amPrefixRepairWords56.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords57 : List CosetSolutionWord := [
  ⟨(37208, 12551, 9), 18, 0x1a2801c2491b0540896c089⟩,
  ⟨(37208, 17458, 1), 17, 0x809804920121a0a091a9⟩,
  ⟨(37208, 17458, 6), 17, 0x80980311b03c0866c086⟩,
  ⟨(37208, 17467, 8), 18, 0x1cb11c096897041206804f0⟩,
  ⟨(37208, 17467, 10), 18, 0x1cb11c09689704c02b804f0⟩,
  ⟨(37327, 2253, 2), 17, 0x809823b52149101585a9⟩,
  ⟨(37884, 722, 2), 18, 0x12e22831344503b42d825a7⟩,
  ⟨(37884, 722, 10), 18, 0x67791515348f51580605ca⟩,
  ⟨(37884, 8872, 1), 18, 0x1a2801c26ac2b240ed82087⟩,
  ⟨(37884, 8872, 8), 18, 0x1a2801c2699a90915022c87⟩,
  ⟨(37884, 8872, 9), 18, 0x1a2801c2699a922a04590e4⟩,
  ⟨(37884, 8872, 11), 18, 0x1a0690c5715a1484f053564⟩,
  ⟨(37884, 14492, 8), 18, 0x1a2801c02417042a0141144⟩,
  ⟨(37884, 20132, 0), 18, 0x1a2801c0811643120b69e04⟩,
  ⟨(37884, 20132, 8), 18, 0x1a2801c2699ab6850121c2a⟩,
  ⟨(37895, 5887, 3), 18, 0x1a2801c04c026240c45c0c1⟩,
]

private theorem amPrefixRepairWords57_checked :
    amPrefixRepairWords57.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords58 : List CosetSolutionWord := [
  ⟨(38340, 25415, 2), 18, 0x4e31543621900b56149121⟩,
  ⟨(38340, 25415, 5), 18, 0x10334ac2a4876912d49104⟩,
  ⟨(38351, 2868, 6), 18, 0xc26952c299a65408821db0⟩,
  ⟨(38351, 2868, 10), 17, 0x6134a9614cd434280a9b0⟩,
  ⟨(38666, 2541, 5), 18, 0x10130678086882c274920a⟩,
  ⟨(38666, 2541, 6), 18, 0x101306d014f0334d0305a7⟩,
  ⟨(38666, 2541, 8), 18, 0x1a2801c0690e14b530491a7⟩,
  ⟨(38666, 2541, 11), 18, 0x1a2801c06914441121411a7⟩,
  ⟨(38666, 4817, 0), 17, 0x809803c086235105b4f0⟩,
  ⟨(38666, 4817, 1), 17, 0x809803c08b68504334f0⟩,
  ⟨(38666, 4817, 2), 17, 0x809803c0862352134150⟩,
  ⟨(38666, 4817, 3), 18, 0x1a2801c06854d0ae0b6ac8a⟩,
  ⟨(38666, 4817, 4), 17, 0x809803c08b685305b4f0⟩,
  ⟨(38666, 4817, 5), 18, 0xcc38989640e143550404cd⟩,
  ⟨(38666, 4817, 6), 18, 0x1a2801c0684f022da60988a⟩,
  ⟨(38666, 4817, 7), 17, 0x80980534260c124334f0⟩,
]

private theorem amPrefixRepairWords58_checked :
    amPrefixRepairWords58.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords59 : List CosetSolutionWord := [
  ⟨(38666, 4817, 8), 18, 0x1a2801c06854d0982b21827⟩,
  ⟨(38666, 4817, 9), 17, 0x809805342b8112d5c150⟩,
  ⟨(38666, 4817, 10), 17, 0x809805342b8110134150⟩,
  ⟨(38666, 4817, 11), 18, 0x1a2801c0684f022dab82c27⟩,
  ⟨(38666, 19937, 0), 17, 0x80982685500a0890a027⟩,
  ⟨(38666, 19937, 3), 17, 0x80982684ed225a982427⟩,
  ⟨(38666, 20224, 4), 18, 0x900a9c71a12d4c42c89c8e⟩,
  ⟨(38666, 20224, 8), 17, 0x80982690e4590c1591aa⟩,
  ⟨(38666, 20224, 9), 18, 0x1c721c070b46d0a20d4114d⟩,
  ⟨(38666, 20224, 11), 17, 0x8098269141334d0311aa⟩,
  ⟨(38666, 30356, 0), 17, 0x8098268550224880a487⟩,
  ⟨(38666, 30356, 1), 18, 0x1a2801c254089234c14c0f0⟩,
  ⟨(38666, 30356, 2), 18, 0x1a2801c254088685644b550⟩,
  ⟨(38666, 30356, 3), 17, 0x80982684ed0a2086a087⟩,
  ⟨(38666, 30356, 4), 18, 0xc28010c01c266914d40504⟩,
  ⟨(38666, 30356, 5), 17, 0x80982684ed0a4298202a⟩,
]

private theorem amPrefixRepairWords59_checked :
    amPrefixRepairWords59.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords60 : List CosetSolutionWord := [
  ⟨(38666, 30356, 6), 18, 0x1a2801c23b428810cd440f0⟩,
  ⟨(38666, 30356, 7), 18, 0x1a2801c23b428811614c0f0⟩,
  ⟨(38666, 30356, 8), 17, 0x8098268550221a88202a⟩,
  ⟨(38666, 30356, 9), 17, 0x80982684ed0a2092242a⟩,
  ⟨(38666, 30356, 10), 17, 0x8098268550224896a087⟩,
  ⟨(38666, 30356, 11), 17, 0x80982684ed0a4282242a⟩,
  ⟨(38666, 31076, 0), 18, 0x1a2801c0684f00ac860ac2a⟩,
  ⟨(38666, 31076, 3), 18, 0x1a2801c06854d219a68182a⟩,
  ⟨(38682, 2537, 11), 18, 0xa0a9a360cca22828219a4⟩,
  ⟨(38682, 3137, 11), 18, 0x1a0691a270910511a9810c4⟩,
  ⟨(38682, 4816, 3), 18, 0xce0917058a287856442c24⟩,
  ⟨(38682, 4816, 8), 18, 0xcc389896402a224266ada1⟩,
  ⟨(38682, 4821, 11), 18, 0x101306d10ccd484e90c14d⟩,
  ⟨(38682, 20228, 8), 18, 0x4d2340c110cd5120b69101⟩,
  ⟨(38682, 25244, 8), 18, 0x2e0b94f3c48a6056313482⟩,
  ⟨(38682, 30352, 8), 17, 0x614008601412402682c29⟩,
]

private theorem amPrefixRepairWords60_checked :
    amPrefixRepairWords60.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords61 : List CosetSolutionWord := [
  ⟨(38682, 30357, 3), 18, 0xc28010c12130592066a5b0⟩,
  ⟨(38682, 30357, 11), 18, 0xc28010c11c86240e9221b0⟩,
  ⟨(38868, 20371, 2), 18, 0xac0b86c02a046c16d34170⟩,
  ⟨(38868, 20371, 4), 18, 0xb13bc6c02a046c16d590d0⟩,
  ⟨(38879, 3590, 9), 18, 0x1a90346670d416982624164⟩,
  ⟨(38879, 3590, 10), 17, 0x8098224144818896a5a1⟩,
  ⟨(39030, 7416, 11), 18, 0x16e48d4c538ad025a682c8a⟩,
  ⟨(39266, 19337, 0), 18, 0x1a2801c2306092348782207⟩,
  ⟨(39266, 19337, 1), 18, 0x6d384e060d703342d0ada4⟩,
  ⟨(39266, 19337, 10), 18, 0xcc38989725ab690cd22206⟩,
  ⟨(39266, 19337, 11), 18, 0xcc3814d50589610cd2242b⟩,
  ⟨(39266, 19340, 1), 17, 0x809804356d240890a08b⟩,
  ⟨(39266, 19340, 4), 18, 0x1c62b4475c0462360922607⟩,
  ⟨(39266, 19340, 9), 18, 0x10130b03886d4c10143427⟩,
  ⟨(39266, 19340, 10), 18, 0xcc38989640e1585105416d⟩,
  ⟨(39266, 19340, 11), 18, 0x1305820271d40684e53890d⟩,
]

private theorem amPrefixRepairWords61_checked :
    amPrefixRepairWords61.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords62 : List CosetSolutionWord := [
  ⟨(39266, 30352, 1), 17, 0x80980405a16a02621e01⟩,
  ⟨(39266, 30352, 3), 18, 0x1a4700f14b5314848823510⟩,
  ⟨(39266, 30352, 4), 17, 0x80980405a16a5ab21e01⟩,
  ⟨(39266, 30352, 8), 18, 0xcc38989641644b48609e04⟩,
  ⟨(39266, 30352, 9), 17, 0x15b48e510d1582092a4c3⟩,
  ⟨(39266, 30352, 10), 18, 0x1d02a20548da5510e040da8⟩,
  ⟨(39266, 30352, 11), 18, 0x471182c040cd8854d7a9ca⟩,
  ⟨(39266, 30353, 8), 17, 0x8098044086685aa219aa⟩,
  ⟨(39266, 35368, 11), 18, 0xc2506246902c218a8895c6⟩,
  ⟨(39268, 7384, 0), 18, 0xa7890ed0b891144a90a9ab⟩,
  ⟨(39268, 7384, 3), 18, 0x4431148684c58822d53ca2⟩,
  ⟨(39268, 7384, 5), 18, 0x60b4ac2a6012288d49201⟩,
  ⟨(39268, 7384, 11), 18, 0x6a1b04d219910a8870b029⟩,
  ⟨(39268, 18404, 0), 18, 0x12c80945501505316c02429⟩,
  ⟨(39268, 18404, 3), 18, 0xac3c0e478e22305a82208d⟩,
  ⟨(39268, 18404, 7), 18, 0x1c0198ad12c480a1b00a82b⟩,
]

private theorem amPrefixRepairWords62_checked :
    amPrefixRepairWords62.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords63 : List CosetSolutionWord := [
  ⟨(39273, 5887, 1), 18, 0x1a481da3509aa681e561dc1⟩,
  ⟨(39273, 5887, 4), 18, 0x8c23c878b4ec13dc550dee⟩,
  ⟨(39273, 5887, 10), 18, 0x1a2801c04b4296850d44130⟩,
  ⟨(39273, 16680, 7), 17, 0x80982410c15c0f040488⟩,
  ⟨(39273, 16680, 9), 17, 0x80982410c13054443609⟩,
  ⟨(39273, 21981, 0), 18, 0x1c602846540a60c0c4691a6⟩,
  ⟨(39273, 21981, 1), 18, 0x503060d0a5e561544884c4⟩,
  ⟨(39273, 21981, 2), 18, 0x4d4102b0b5468b8ee1b0b1⟩,
  ⟨(39273, 21981, 4), 18, 0x16d33a08530296c1216bc70⟩,
  ⟨(39273, 21981, 6), 18, 0x1c601c68814cd4c14123608⟩,
  ⟨(39273, 21981, 10), 18, 0x1c601c68814cd5848d81e06⟩,
  ⟨(39273, 21981, 11), 18, 0x18471c300a2013b84821862⟩,
  ⟨(39273, 24237, 3), 18, 0x60a04c022080c124829b0⟩,
  ⟨(39273, 26896, 3), 18, 0x60b4ac299a46c104390f0⟩,
  ⟨(39276, 22744, 0), 18, 0xce305a48244f5c5a45860a⟩,
  ⟨(39276, 22744, 3), 18, 0x4e301a0621c44402430489⟩,
]

private theorem amPrefixRepairWords63_checked :
    amPrefixRepairWords63.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWordsPart7 : List CosetSolutionWord :=
  amPrefixRepairWords56 ++
  amPrefixRepairWords57 ++
  amPrefixRepairWords58 ++
  amPrefixRepairWords59 ++
  amPrefixRepairWords60 ++
  amPrefixRepairWords61 ++
  amPrefixRepairWords62 ++
  amPrefixRepairWords63

theorem amPrefixRepairWordsPart7_checked : amPrefixRepairWordsPart7.all (CosetSolutionWord.check [14, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, amPrefixRepairWordsPart7,
    amPrefixRepairWords56_checked,
    amPrefixRepairWords57_checked,
    amPrefixRepairWords58_checked,
    amPrefixRepairWords59_checked,
    amPrefixRepairWords60_checked,
    amPrefixRepairWords61_checked,
    amPrefixRepairWords62_checked,
    amPrefixRepairWords63_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
