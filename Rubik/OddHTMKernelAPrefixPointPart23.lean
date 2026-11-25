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

def aPrefixPointWords184 : List CosetSolutionWord := [
  ⟨(39273, 1456, 3), 17, 0x26ae044b42a62dc462588⟩,
  ⟨(39273, 16680, 1), 17, 0x612e0d099ab81407020a1⟩,
  ⟨(39273, 16680, 5), 17, 0x23b489834901a4b011807⟩,
  ⟨(39273, 16680, 11), 17, 0x250608206047a22472d87⟩,
  ⟨(39273, 21981, 9), 17, 0x92a4901a426112012214d⟩,
  ⟨(39273, 26896, 1), 17, 0x81de3885e57848823550⟩,
  ⟨(39273, 26896, 8), 17, 0x46182b691643b9ea23c23⟩,
  ⟨(39273, 26896, 11), 17, 0x462e0b241305118a0a823⟩,
  ⟨(39276, 22744, 2), 17, 0x55404f2b4712b4860c0f0⟩,
  ⟨(39276, 22744, 10), 17, 0x3540ab1a8092b60b21da1⟩,
  ⟨(39276, 26228, 6), 17, 0x25c0270b504024aa12c68⟩,
  ⟨(39276, 26228, 9), 17, 0x100a4813c123434a91986b⟩,
  ⟨(39276, 26228, 10), 17, 0x2305aa80524024aa12c68⟩,
  ⟨(39276, 26228, 11), 17, 0x7480e4309104b48a0a86b⟩,
  ⟨(39282, 2541, 8), 17, 0x4544f10a82e23828281a2⟩,
  ⟨(39282, 4216, 2), 17, 0x60a5a9391a3588e2804c1⟩
]

private theorem aPrefixPointWords184_checked : aPrefixPointWords184.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords185 : List CosetSolutionWord := [
  ⟨(39282, 4216, 5), 17, 0x43052d49c8d1ac4714026⟩,
  ⟨(39282, 4216, 6), 17, 0x458510520901984a1342b⟩,
  ⟨(39282, 4216, 7), 17, 0xb0a20a412033094268561⟩,
  ⟨(39282, 4816, 11), 17, 0x10328aa694501246230540⟩,
  ⟨(39282, 4820, 11), 17, 0x688861400811944821a8⟩,
  ⟨(39282, 25245, 8), 16, 0x435604820558cca225aa⟩,
  ⟨(39282, 25944, 3), 17, 0x26a429224277222a799c4⟩,
  ⟨(39282, 31076, 0), 17, 0x820880a08a8311153cce⟩,
  ⟨(39287, 5880, 6), 17, 0x23c08b8348d2ac6d02047⟩,
  ⟨(39287, 5880, 10), 17, 0xb119b00ae066940a024a1⟩,
  ⟨(39287, 5880, 11), 17, 0x2505a6205a4619c48a5e7⟩,
  ⟨(39287, 10096, 3), 17, 0x2819a4485a70185002008⟩,
  ⟨(39287, 12309, 4), 17, 0x82a08d1a02b111a121d30⟩,
  ⟨(39287, 13000, 8), 17, 0x4899a60c164539e723823⟩,
  ⟨(39287, 13000, 10), 17, 0x69d8570583604862414d⟩,
  ⟨(39287, 13000, 11), 17, 0x4899a62350d3922709c23⟩
]

private theorem aPrefixPointWords185_checked : aPrefixPointWords185.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords186 : List CosetSolutionWord := [
  ⟨(39294, 20064, 1), 16, 0x21c0d02c67140a78248b⟩,
  ⟨(39294, 20064, 2), 17, 0x4381a058ce281566225a6⟩,
  ⟨(39294, 20064, 8), 16, 0x21c0d02c67140a7821a6⟩,
  ⟨(39294, 20064, 10), 17, 0x21a8ad2984a1c00a82026⟩,
  ⟨(39294, 20064, 11), 17, 0x21a8ad2984a1c00a825ab⟩,
  ⟨(39294, 23016, 0), 17, 0x54914538565021a780501⟩,
  ⟨(39294, 23016, 4), 17, 0x68184d2b8101302782c26⟩,
  ⟨(39294, 23016, 6), 17, 0x591880ade44b8ef2402c⟩,
  ⟨(39294, 23016, 7), 17, 0x86a1412a44d0c0ad50d61⟩,
  ⟨(39294, 23016, 10), 17, 0x103404431110128470ac26⟩,
  ⟨(39294, 23016, 11), 17, 0xb199a25056041501240c1⟩,
  ⟨(39335, 2512, 4), 17, 0x23048660607091c16854f⟩,
  ⟨(39335, 2512, 5), 17, 0x24b60b0402d394e13b46a⟩,
  ⟨(39335, 2512, 6), 17, 0x24b60b1402d509413b4aa⟩,
  ⟨(39335, 2512, 8), 17, 0x23048661c905058a2408c⟩,
  ⟨(39335, 2512, 9), 17, 0x23048661c300c4245342f⟩
]

private theorem aPrefixPointWords186_checked : aPrefixPointWords186.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords187 : List CosetSolutionWord := [
  ⟨(39335, 2512, 10), 17, 0x2404860402d394e13b46a⟩,
  ⟨(39335, 2997, 4), 17, 0x55094440c5013570384c4⟩,
  ⟨(39335, 2997, 8), 17, 0x55094440c50134c13b564⟩,
  ⟨(39335, 2997, 9), 17, 0x55094440c501350d51124⟩,
  ⟨(39335, 20094, 4), 16, 0x381a058ce280c878248b⟩,
  ⟨(39335, 20094, 8), 16, 0x381a058ce280c87821a6⟩,
  ⟨(39335, 20094, 10), 17, 0x70340b19c501a9a70ac8b⟩,
  ⟨(39335, 20094, 11), 17, 0x72b4a6040101342922828⟩,
  ⟨(39513, 13078, 1), 17, 0xb19e0048cf030d4538143⟩,
  ⟨(39513, 13078, 11), 17, 0xa824b039605434e358501⟩,
  ⟨(39513, 20800, 5), 17, 0x25b60903430501413c06a⟩,
  ⟨(39513, 20800, 6), 17, 0x25b6091343038ce13c0aa⟩,
  ⟨(39513, 20800, 11), 17, 0x2304885308d0aa2a6a82f⟩,
  ⟨(39513, 25821, 2), 17, 0x91a1a621c6b024860a5a4⟩,
  ⟨(39513, 25821, 4), 17, 0x5380e13140d040d051164⟩,
  ⟨(39513, 25821, 5), 17, 0x43c06621d64801102c049⟩
]

private theorem aPrefixPointWords187_checked : aPrefixPointWords187.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords188 : List CosetSolutionWord := [
  ⟨(39513, 25821, 11), 17, 0x5380e13140d04164534c4⟩,
  ⟨(39513, 36462, 1), 16, 0x50da36981022c2a818ab⟩,
  ⟨(39513, 36462, 4), 17, 0xe4b0e13b96c1242982144⟩,
  ⟨(39513, 36462, 6), 17, 0x81b510334a60111034130⟩,
  ⟨(39513, 36462, 8), 17, 0xe4b0e13b96c00510434c4⟩,
  ⟨(39513, 36462, 9), 17, 0xe4b0e13b96c124275b4c4⟩,
  ⟨(39513, 36462, 11), 17, 0x9040e48354330d0d41164⟩,
  ⟨(39727, 18452, 6), 16, 0x824480c0504b428094d0⟩,
  ⟨(39727, 18452, 10), 17, 0x5862822dc14bcef534ec⟩,
  ⟨(39727, 22837, 4), 17, 0x4b60b0402d394e13b467⟩,
  ⟨(39727, 22837, 5), 17, 0x4048609d8a811878282e⟩,
  ⟨(39727, 22837, 6), 17, 0x5b60b891a7091e48114e⟩,
  ⟨(39727, 22837, 9), 17, 0x4b60b1402d509413b4a7⟩,
  ⟨(39727, 28632, 0), 17, 0x3388e140870134c154161⟩,
  ⟨(39727, 28632, 1), 17, 0x10034b040da1590e182468⟩,
  ⟨(39727, 28632, 2), 17, 0x2220482a86614090591a9⟩
]

private theorem aPrefixPointWords188_checked : aPrefixPointWords188.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords189 : List CosetSolutionWord := [
  ⟨(39727, 28632, 3), 17, 0x3388e140870135243b501⟩,
  ⟨(39727, 28632, 5), 17, 0x3388e14087013570510c1⟩,
  ⟨(39727, 28632, 6), 17, 0x3388e1408701350d38521⟩,
  ⟨(39727, 28632, 8), 17, 0x2225c88a9e6706015c088⟩,
  ⟨(39727, 32058, 0), 17, 0x115bce13c52f019a853501⟩,
  ⟨(39727, 32058, 3), 17, 0x115bce13c52f01d2430521⟩,
  ⟨(39727, 32058, 4), 17, 0xb11c906a9a5414d05b501⟩,
  ⟨(39727, 32058, 6), 17, 0xb134e483545414d05b501⟩,
  ⟨(39727, 32058, 7), 17, 0x115bce13c52f0215058521⟩,
  ⟨(39727, 32058, 8), 17, 0x2690c43060602c4d02410⟩,
  ⟨(39727, 32058, 10), 17, 0x86ae08228cd1b44b2c049⟩,
  ⟨(39759, 28224, 3), 17, 0xd19c6829cad0248b0a827⟩,
  ⟨(39759, 31076, 0), 17, 0xe0a98a8890c0aa0a7a8c1⟩,
  ⟨(39985, 18432, 2), 17, 0xa1406d58145501304402d⟩,
  ⟨(39985, 18432, 4), 16, 0x534476892d1a08b2c16d⟩,
  ⟨(39985, 18432, 8), 17, 0x12284d120aa0406a82da9⟩
]

private theorem aPrefixPointWords189_checked : aPrefixPointWords189.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords190 : List CosetSolutionWord := [
  ⟨(39985, 18432, 9), 17, 0x438e0382c0d218276aca6⟩,
  ⟨(39985, 18432, 11), 17, 0x229c6d1a4072c047819a8⟩,
  ⟨(39985, 34248, 2), 17, 0x26a4905c1a0494e35816d⟩,
  ⟨(39985, 34248, 4), 17, 0xc2380f0b1244b02a82029⟩,
  ⟨(39985, 34248, 5), 17, 0x485c6226215b0f10c08e⟩,
  ⟨(39985, 34248, 8), 17, 0xb69943500ea19a053a466⟩,
  ⟨(39985, 34248, 9), 17, 0xa0400d1adaa120ad508c5⟩,
  ⟨(40019, 4747, 0), 17, 0x24b481391a61444d03c49⟩,
  ⟨(40019, 4747, 1), 17, 0x21a500415302260a20965⟩,
  ⟨(40019, 4747, 2), 17, 0x15960150da90ada60b40b⟩,
  ⟨(40019, 4747, 3), 17, 0x243481385a82bcad1c4a8⟩,
  ⟨(40019, 4747, 9), 17, 0x53b1053406e5344d50930⟩,
  ⟨(40019, 4747, 10), 17, 0x24060d5342988e2179628⟩,
  ⟨(40019, 4747, 11), 17, 0x2434813920b1305003848⟩,
  ⟨(40020, 33765, 9), 17, 0x224661c009010ca819a1⟩,
  ⟨(40023, 22395, 9), 17, 0xd1b4472b4062a8102a42b⟩
]

private theorem aPrefixPointWords190_checked : aPrefixPointWords190.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords191 : List CosetSolutionWord := [
  ⟨(40068, 30940, 0), 17, 0x1505645b5015404b13408⟩,
  ⟨(40068, 30940, 4), 17, 0x9818280a48980cc369530⟩,
  ⟨(40068, 30940, 6), 17, 0x38606699eb79188629a9⟩,
  ⟨(40068, 31659, 2), 17, 0x680570685462096281530⟩,
  ⟨(40068, 31659, 4), 17, 0x4b02f5c4eb805a14b56f⟩,
  ⟨(40068, 31659, 6), 17, 0x68356149e02511a5699aa⟩,
  ⟨(40068, 31659, 8), 16, 0x491a622da9098a612809⟩,
  ⟨(40068, 31659, 11), 17, 0x13402b8342a3104b140a9⟩,
  ⟨(40163, 3043, 0), 17, 0x70c0703860a1a20d43541⟩,
  ⟨(40163, 3043, 1), 17, 0x10512072b4a81a0861b426⟩,
  ⟨(40163, 3043, 3), 17, 0xa0b46d505a71a60d4c144⟩,
  ⟨(40163, 3043, 4), 17, 0x8121aa2a0a629daa2202b⟩,
  ⟨(40163, 3043, 6), 17, 0x81184a818a6284ed3a606⟩,
  ⟨(40163, 3043, 7), 17, 0x81184a818a629daa2202b⟩,
  ⟨(40163, 3043, 8), 17, 0x70c0703860a1a4814c0e1⟩,
  ⟨(40163, 3043, 9), 17, 0x81184a818a62aa072202b⟩
]

private theorem aPrefixPointWords191_checked : aPrefixPointWords191.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart23 : List CosetSolutionWord :=
  aPrefixPointWords184 ++
  aPrefixPointWords185 ++
  aPrefixPointWords186 ++
  aPrefixPointWords187 ++
  aPrefixPointWords188 ++
  aPrefixPointWords189 ++
  aPrefixPointWords190 ++
  aPrefixPointWords191

theorem aPrefixPointWordsPart23_checked : aPrefixPointWordsPart23.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart23,
    aPrefixPointWords184_checked,
    aPrefixPointWords185_checked,
    aPrefixPointWords186_checked,
    aPrefixPointWords187_checked,
    aPrefixPointWords188_checked,
    aPrefixPointWords189_checked,
    aPrefixPointWords190_checked,
    aPrefixPointWords191_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
