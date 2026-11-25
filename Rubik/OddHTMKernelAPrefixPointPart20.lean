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

def aPrefixPointWords160 : List CosetSolutionWord := [
  ⟨(32472, 19851, 5), 17, 0x3048969c4a24047229a0⟩,
  ⟨(32472, 19851, 6), 17, 0x580e0a390e03102b0a9a3⟩,
  ⟨(32472, 19851, 7), 17, 0x30489711a7711a43b0e1⟩,
  ⟨(32472, 19851, 8), 17, 0x30489711a13bced38627⟩,
  ⟨(32472, 19851, 11), 17, 0x30489611a15314d385e7⟩,
  ⟨(32472, 21224, 3), 17, 0x3501443140d040d0384cd⟩,
  ⟨(32472, 21224, 7), 17, 0x2218061a8a80348d49206⟩,
  ⟨(32472, 21224, 11), 17, 0x221a2b71d89891a443426⟩,
  ⟨(32472, 35436, 0), 16, 0x38a02494e068ced429a9⟩,
  ⟨(32472, 35436, 3), 16, 0x38a02494e068ccb09888⟩,
  ⟨(32472, 35436, 7), 17, 0x71404929c0d29daa0a488⟩,
  ⟨(32472, 35436, 10), 16, 0x38a02494e068d50584ca⟩,
  ⟨(32492, 4031, 1), 17, 0xb801a81416069890490c0⟩,
  ⟨(32492, 4031, 4), 17, 0xd09c2d584c5388c334124⟩,
  ⟨(32492, 4031, 5), 17, 0xa00d608092d1a02482c86⟩,
  ⟨(32492, 4031, 9), 17, 0x4381a058ce2815280a60b⟩
]

private theorem aPrefixPointWords160_checked : aPrefixPointWords160.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords161 : List CosetSolutionWord := [
  ⟨(32492, 4031, 10), 16, 0x69c90585225404f33511⟩,
  ⟨(32492, 9012, 2), 17, 0x54914538565021a78052d⟩,
  ⟨(32492, 9012, 3), 17, 0x269890441a230d4540924⟩,
  ⟨(32492, 9012, 4), 17, 0x269826821cf5380f24451⟩,
  ⟨(32492, 9012, 7), 17, 0xb22e02809a5540890a467⟩,
  ⟨(32492, 9012, 9), 17, 0x1111de87a84c03227710ef⟩,
  ⟨(32640, 35462, 2), 16, 0x81c8d485605340c440ce⟩,
  ⟨(32640, 35462, 5), 17, 0x438a02494e068d660ada9⟩,
  ⟨(32640, 35462, 6), 17, 0xd2288d485033810543564⟩,
  ⟨(32640, 35462, 7), 17, 0x968a06035228208d59102⟩,
  ⟨(32640, 35462, 9), 17, 0xa1152268170298246a488⟩,
  ⟨(32640, 39667, 1), 17, 0x9225a0682035348b0aca7⟩,
  ⟨(32640, 39667, 3), 17, 0x8208d336004154330164⟩,
  ⟨(32640, 39667, 5), 17, 0xe01d866280f13dc7890ec⟩,
  ⟨(32640, 39667, 6), 17, 0x8202869a2c5444c2380e⟩,
  ⟨(32640, 39667, 10), 17, 0x3591433852311a0768570⟩
]

private theorem aPrefixPointWords161_checked : aPrefixPointWords161.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords162 : List CosetSolutionWord := [
  ⟨(32660, 3883, 0), 17, 0x70340b19c50190f032a0b⟩,
  ⟨(32660, 3883, 1), 17, 0x70340b19c5019e0a0ac86⟩,
  ⟨(32660, 3883, 2), 17, 0x70340b19c501914d4850a⟩,
  ⟨(32660, 3883, 3), 17, 0x70340b19c50191090a086⟩,
  ⟨(32660, 17795, 1), 17, 0x220482a86614090591a8⟩,
  ⟨(32660, 17795, 3), 17, 0x55094440c501350d38510⟩,
  ⟨(32660, 17795, 8), 17, 0x221c989deb7120434028⟩,
  ⟨(32660, 31132, 0), 17, 0x24b606605a43c4ed391ea⟩,
  ⟨(32660, 31132, 1), 17, 0x24048b61c2d2454d0b8e1⟩,
  ⟨(32660, 31132, 4), 17, 0x3815a13c1a34c1a80aa03⟩,
  ⟨(32660, 31132, 8), 17, 0x24048b7288d511e482a27⟩,
  ⟨(32660, 31132, 9), 17, 0x24048b81c0a2340722a02⟩,
  ⟨(32660, 31132, 11), 17, 0x24048b61c2d391e482987⟩,
  ⟨(33050, 2521, 5), 17, 0xd5116122140690e23b490⟩,
  ⟨(33050, 2521, 6), 17, 0x10390c1224e0811425408d⟩,
  ⟨(33050, 4217, 0), 17, 0xd3860701c2d02e0d304ed⟩
]

private theorem aPrefixPointWords162_checked : aPrefixPointWords162.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords163 : List CosetSolutionWord := [
  ⟨(33050, 20208, 4), 17, 0xd3910122ce26914053490⟩,
  ⟨(33050, 20208, 9), 17, 0x105112121942810e03c08d⟩,
  ⟨(33050, 35372, 0), 17, 0x10385a711c301260d404f0⟩,
  ⟨(33066, 9357, 0), 17, 0x30089034661a9b0591a9⟩,
  ⟨(33066, 9357, 2), 17, 0x710cc3bd017a0304b521⟩,
  ⟨(33066, 9357, 3), 17, 0xd5060729c2d02481410f0⟩,
  ⟨(33066, 9357, 4), 17, 0xb01e092360a81523684e1⟩,
  ⟨(33066, 9357, 7), 17, 0x79171539217242d44101⟩,
  ⟨(33066, 9357, 8), 17, 0x30da540cc43408a82c82⟩,
  ⟨(33066, 9357, 9), 17, 0x6029a8241a76950380541⟩,
  ⟨(33066, 9357, 11), 17, 0xd5060729c2d0220d490f0⟩,
  ⟨(33066, 18256, 0), 17, 0x10390c122c4a800aa03427⟩,
  ⟨(33066, 19341, 1), 17, 0xa0c0b0506072ae0d304ed⟩,
  ⟨(33066, 19341, 4), 17, 0x44088205ab09525808c2⟩,
  ⟨(33066, 19341, 5), 17, 0xa0c0b05060729881584ed⟩,
  ⟨(33066, 19341, 6), 17, 0x70b4ad385aa2ac8130550⟩
]

private theorem aPrefixPointWords163_checked : aPrefixPointWords163.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords164 : List CosetSolutionWord := [
  ⟨(33066, 19341, 9), 17, 0x4b489206060950568962⟩,
  ⟨(33066, 19341, 10), 17, 0x70b4ad385aa29a0d58550⟩,
  ⟨(33066, 19341, 11), 17, 0x30e00488e90c09059120⟩,
  ⟨(33066, 25965, 0), 17, 0xd390c122c5021c6a69150⟩,
  ⟨(33066, 36088, 2), 17, 0x70c0703860a1a20d4854d⟩,
  ⟨(33066, 36088, 4), 17, 0x70c0703860a1a4814054d⟩,
  ⟨(33066, 36088, 5), 17, 0x25c08b205a808cc380120⟩,
  ⟨(33066, 36088, 6), 17, 0x2334862060908d6368100⟩,
  ⟨(33066, 36088, 7), 17, 0xa0b46d505a71a60d404f0⟩,
  ⟨(33066, 36088, 8), 17, 0x2415a2580eb0b48d49162⟩,
  ⟨(33066, 36088, 9), 17, 0xa0b46d505a71a081484f0⟩,
  ⟨(33066, 39808, 0), 17, 0x24088b140a82a9b04920b⟩,
  ⟨(33066, 39808, 1), 17, 0x26112e545618ac30334c1⟩,
  ⟨(33066, 39808, 3), 17, 0x10505a719c3012c81310ed⟩,
  ⟨(33066, 39808, 5), 17, 0x812a06241a780cc568541⟩,
  ⟨(33066, 39808, 6), 17, 0x911dab2360a68d65804e1⟩
]

private theorem aPrefixPointWords164_checked : aPrefixPointWords164.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords165 : List CosetSolutionWord := [
  ⟨(33066, 39808, 8), 17, 0x10505a719c3011a0d590ed⟩,
  ⟨(33066, 39808, 10), 17, 0x28910f3b0c16182d5c161⟩,
  ⟨(33066, 39808, 11), 16, 0x1870024102195059120⟩,
  ⟨(33468, 16686, 4), 17, 0x3b42b8343002c502a067⟩,
  ⟨(33468, 16686, 5), 17, 0x2590d0690e11ac4a2a408⟩,
  ⟨(33468, 16686, 11), 17, 0x5120620601899e1625c7⟩,
  ⟨(33479, 15125, 11), 17, 0xe03cae2bc0c0920170582⟩,
  ⟨(33479, 31649, 10), 17, 0x829e2891e07a09038490⟩,
  ⟨(33479, 32297, 0), 17, 0x2698ac1c0ae1ac2d44144⟩,
  ⟨(33479, 32297, 2), 17, 0x80ac4469867804e38016d⟩,
  ⟨(33479, 32297, 4), 17, 0x982c4482c0a094ed01d2d⟩,
  ⟨(33479, 32297, 5), 17, 0x26a9c9611e67c02d4402a⟩,
  ⟨(33479, 32297, 6), 17, 0x102a602309a80182b8202d⟩,
  ⟨(33479, 32297, 8), 17, 0x26a848034460402b22a0a⟩,
  ⟨(33479, 32297, 9), 17, 0x33c0ab19ca9022043b604⟩,
  ⟨(33479, 40173, 0), 17, 0x53203605c56412169c90⟩
]

private theorem aPrefixPointWords165_checked : aPrefixPointWords165.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords166 : List CosetSolutionWord := [
  ⟨(33479, 40173, 2), 17, 0x5540490286b1360909da4⟩,
  ⟨(33479, 40173, 3), 17, 0x535e0792227b4c481c90⟩,
  ⟨(33479, 40173, 4), 17, 0x43113069c882b4871a0a9⟩,
  ⟨(33479, 40173, 10), 17, 0x829e2891e07a1b0234ed⟩,
  ⟨(34108, 16, 3), 16, 0x4b4aa208e36988a3c0ad⟩,
  ⟨(34108, 16, 5), 17, 0x21a01492072986d2a0a8⟩,
  ⟨(34108, 16, 9), 17, 0xb0b501589aa134902188a⟩,
  ⟨(34113, 16432, 11), 16, 0x9550138b01b06b09db0⟩,
  ⟨(34127, 34536, 0), 17, 0x85b40909c661348d02803⟩,
  ⟨(34127, 34536, 1), 17, 0x903564334892ac614c1ab⟩,
  ⟨(34127, 34536, 3), 17, 0x56a9a35416258a0902c4d⟩,
  ⟨(34127, 34536, 5), 17, 0x280540889a07816d805aa⟩,
  ⟨(34127, 34536, 7), 17, 0x1434cd5017058cc36a145⟩,
  ⟨(34127, 34536, 8), 17, 0x5380d04816068da708d6d⟩,
  ⟨(34127, 34536, 9), 17, 0x381e055416258a0902c4d⟩,
  ⟨(34127, 36583, 3), 17, 0x7692055090181d614846d⟩
]

private theorem aPrefixPointWords166_checked : aPrefixPointWords166.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords167 : List CosetSolutionWord := [
  ⟨(34127, 36583, 8), 15, 0x18891a886814c2229a9⟩,
  ⟨(34127, 36583, 9), 17, 0x9218a7226034808a82910⟩,
  ⟨(34127, 36583, 11), 17, 0xa6c110024104988668d25⟩,
  ⟨(34608, 35527, 0), 17, 0x912da269505401a5688e3⟩,
  ⟨(34608, 35527, 2), 17, 0x305ab205a86bd6f2310c⟩,
  ⟨(34608, 35527, 3), 17, 0xb2852d2214d409036c087⟩,
  ⟨(34608, 35527, 4), 17, 0x269dc18054c590268282c⟩,
  ⟨(34608, 35527, 5), 17, 0x34086834886bccf0b12c⟩,
  ⟨(34608, 35527, 6), 17, 0x5c02b834296bd6f2310c⟩,
  ⟨(34608, 35527, 7), 17, 0xf534e06c0e3881c881c2e⟩,
  ⟨(34608, 35527, 8), 17, 0x5c026205a86bd6f2310c⟩,
  ⟨(34608, 35527, 9), 17, 0x6135254344b012066c0d0⟩,
  ⟨(34608, 35527, 11), 17, 0x3408b205a96bccf0b12c⟩,
  ⟨(34800, 4351, 1), 17, 0x103952d3ac281b504485a8⟩,
  ⟨(34800, 4351, 3), 17, 0xa2c0aa1a84911c6d12da8⟩,
  ⟨(34800, 4351, 7), 17, 0x40609206068312c23ccf⟩
]

private theorem aPrefixPointWords167_checked : aPrefixPointWords167.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart20 : List CosetSolutionWord :=
  aPrefixPointWords160 ++
  aPrefixPointWords161 ++
  aPrefixPointWords162 ++
  aPrefixPointWords163 ++
  aPrefixPointWords164 ++
  aPrefixPointWords165 ++
  aPrefixPointWords166 ++
  aPrefixPointWords167

theorem aPrefixPointWordsPart20_checked : aPrefixPointWordsPart20.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart20,
    aPrefixPointWords160_checked,
    aPrefixPointWords161_checked,
    aPrefixPointWords162_checked,
    aPrefixPointWords163_checked,
    aPrefixPointWords164_checked,
    aPrefixPointWords165_checked,
    aPrefixPointWords166_checked,
    aPrefixPointWords167_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
