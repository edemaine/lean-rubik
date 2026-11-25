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

def aPrefixPointWords80 : List CosetSolutionWord := [
  ⟨(15140, 27024, 8), 16, 0x81c8b6c0c2684e2691aa⟩,
  ⟨(15140, 27024, 11), 16, 0x81c86091625342d29c30⟩,
  ⟨(15140, 39813, 1), 17, 0xa2c027121a55054d04101⟩,
  ⟨(15140, 39813, 10), 17, 0x72b42a12605384f003521⟩,
  ⟨(15432, 7690, 5), 17, 0xa801a33c130298891b504⟩,
  ⟨(15432, 7690, 7), 17, 0x1228100186a134aa6a08b⟩,
  ⟨(15432, 7690, 8), 17, 0x19cb02ac471b4076a20b⟩,
  ⟨(15452, 7836, 5), 17, 0x233609605a7892043b8e1⟩,
  ⟨(15452, 26394, 4), 17, 0x96a8886a0471b4491a8ed⟩,
  ⟨(15452, 26394, 5), 17, 0xd284e30984b140281b408⟩,
  ⟨(15452, 26394, 11), 17, 0x1048e043954082ca1384c3⟩,
  ⟨(15452, 28179, 0), 17, 0xa0352d8184719da269603⟩,
  ⟨(15452, 28179, 1), 17, 0xf4454153cd10052d4c0d0⟩,
  ⟨(15452, 28179, 2), 17, 0x6225a669a008150269527⟩,
  ⟨(15452, 28179, 3), 17, 0x90982d491a2591454c067⟩,
  ⟨(15452, 28179, 4), 17, 0xf4454153cd1125a650570⟩
]

private theorem aPrefixPointWords80_checked : aPrefixPointWords80.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords81 : List CosetSolutionWord := [
  ⟨(15452, 28179, 6), 16, 0x38e0382c0d224876a00b⟩,
  ⟨(15452, 28179, 8), 17, 0xf4454153cd1120286a150⟩,
  ⟨(15452, 28179, 10), 17, 0xf4454153cd11202758570⟩,
  ⟨(15452, 36903, 1), 17, 0x81a60b228660208b0a430⟩,
  ⟨(15452, 36903, 3), 17, 0x550141594100356d50570⟩,
  ⟨(15452, 36903, 4), 17, 0x602806818ab2208d81a03⟩,
  ⟨(15452, 36903, 6), 17, 0x45346b228c46812d2b449⟩,
  ⟨(15452, 36903, 8), 17, 0x22d867aa28612044c02b⟩,
  ⟨(15452, 36903, 10), 17, 0x81a60b228660260b6a030⟩,
  ⟨(15452, 36903, 11), 17, 0x550141594100351039110⟩,
  ⟨(15768, 7723, 0), 17, 0x33609705a453d4d51227⟩,
  ⟨(15768, 7723, 2), 17, 0x58488611aa6120454541⟩,
  ⟨(15768, 7723, 5), 17, 0x568daa391405902609e03⟩,
  ⟨(15768, 7723, 6), 17, 0x3360969c0a0c0a721e02⟩,
  ⟨(15768, 7723, 8), 17, 0x584887282d5122481dca⟩,
  ⟨(15768, 7723, 11), 17, 0x5848861c8d3922481dea⟩
]

private theorem aPrefixPointWords81_checked : aPrefixPointWords81.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords82 : List CosetSolutionWord := [
  ⟨(15768, 28156, 0), 16, 0x315614b4ed401050a887⟩,
  ⟨(15768, 28156, 1), 16, 0x509a24154080ced304eb⟩,
  ⟨(15768, 28156, 2), 17, 0xa134482a8102aa070a089⟩,
  ⟨(15768, 28156, 3), 17, 0x81188722a06808c0408c4⟩,
  ⟨(15768, 31870, 2), 17, 0x222c0b19ca904090411ab⟩,
  ⟨(15768, 31870, 3), 17, 0x3380e4594100356d50570⟩,
  ⟨(15768, 31870, 11), 17, 0x222d867aa28612044c02b⟩,
  ⟨(15788, 2860, 2), 17, 0x6219a268a053b4880a06a⟩,
  ⟨(15788, 2860, 3), 17, 0x282c8d4b60258ce548904⟩,
  ⟨(15788, 2860, 4), 17, 0xc129c971c510458a7914e⟩,
  ⟨(15788, 2860, 7), 17, 0x5410e5504c50260a68510⟩,
  ⟨(15788, 2860, 9), 17, 0x282c2b6a5ee3bc0e2304c⟩,
  ⟨(15788, 7809, 1), 16, 0x8288d305023b44e5c12c⟩,
  ⟨(15788, 7809, 4), 17, 0x45020030d42695090a1a6⟩,
  ⟨(15788, 7809, 6), 17, 0x700cc0689101a4246988b⟩,
  ⟨(15788, 7809, 9), 17, 0xd21c8d30565509635b504⟩
]

private theorem aPrefixPointWords82_checked : aPrefixPointWords82.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords83 : List CosetSolutionWord := [
  ⟨(15788, 7809, 10), 17, 0x668209134c082c8d41160⟩,
  ⟨(15842, 2521, 0), 17, 0x304661c00911d41311a9⟩,
  ⟨(15842, 4200, 8), 17, 0xd3860a1a82d12081490ed⟩,
  ⟨(15842, 4800, 0), 17, 0x2435e67858961c244342b⟩,
  ⟨(15842, 4800, 2), 17, 0x24088b140a829db044026⟩,
  ⟨(15842, 4800, 7), 17, 0x248886134a92a9b04b42b⟩,
  ⟨(15842, 4800, 8), 17, 0xd3860a1a82d11881590ed⟩,
  ⟨(15842, 14977, 1), 17, 0x5850d0b4816222771a29⟩,
  ⟨(15842, 14977, 2), 17, 0x70c0703860a1a481404f0⟩,
  ⟨(15842, 14977, 3), 17, 0x23348b834882096281505⟩,
  ⟨(15842, 14977, 4), 17, 0x70c0703860a1a20d484f0⟩,
  ⟨(15842, 14977, 5), 17, 0x2585a6834882096281505⟩,
  ⟨(15842, 14977, 6), 17, 0x23060b83489208c269525⟩,
  ⟨(15842, 14977, 7), 17, 0xa0b46d505a71a0814854d⟩,
  ⟨(15842, 14977, 9), 17, 0xa0b46d505a71a60d4054d⟩,
  ⟨(15842, 14977, 10), 17, 0x305300c0818a58a7ad88⟩
]

private theorem aPrefixPointWords83_checked : aPrefixPointWords83.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords84 : List CosetSolutionWord := [
  ⟨(15842, 20208, 0), 17, 0x2484a92c046011213a9a6⟩,
  ⟨(15842, 30337, 0), 17, 0x33208605eb79c2434029⟩,
  ⟨(15842, 30337, 1), 17, 0x580880406b1a9b05c029⟩,
  ⟨(15842, 30337, 10), 17, 0x300890346619db033428⟩,
  ⟨(15842, 30337, 11), 17, 0x10385aa2a83002081490f0⟩,
  ⟨(15842, 32256, 1), 17, 0xa0c0b0506072988158550⟩,
  ⟨(15842, 32256, 2), 17, 0x24056d0b48172dea625e6⟩,
  ⟨(15842, 32256, 3), 17, 0x44089834862012068cc3⟩,
  ⟨(15842, 32256, 4), 17, 0x405a98348b2010080d63⟩,
  ⟨(15842, 32256, 5), 17, 0xa0c0b0506072ae0d30550⟩,
  ⟨(15842, 32256, 6), 17, 0x70b4ad385aa29a0d584ed⟩,
  ⟨(15842, 32256, 7), 17, 0x2484d00c081799c78a1cb⟩,
  ⟨(15842, 32256, 9), 17, 0x48608834862012068cc3⟩,
  ⟨(15842, 32256, 10), 17, 0x70b4ad385aa2ac81304ed⟩,
  ⟨(15842, 35353, 11), 17, 0x10385aa2a83001881590f0⟩,
  ⟨(15858, 4201, 0), 17, 0x435e67858961c244342b⟩
]

private theorem aPrefixPointWords84_checked : aPrefixPointWords84.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords85 : List CosetSolutionWord := [
  ⟨(15858, 4201, 1), 17, 0x769604509100408a1c0eb⟩,
  ⟨(15858, 4201, 5), 17, 0x10380ab6c0d011c301402a⟩,
  ⟨(15858, 4201, 6), 17, 0xd500a66c16d1282d13427⟩,
  ⟨(15858, 4201, 10), 17, 0xa815a43892d034871b546⟩,
  ⟨(15858, 4201, 11), 17, 0xd3860701c2d02e0d310ed⟩,
  ⟨(15858, 4801, 8), 17, 0x24046b1b408110cd22207⟩,
  ⟨(15858, 4801, 11), 17, 0xd3860701c2d0260d410ed⟩,
  ⟨(15858, 14352, 1), 17, 0xd10d2d82203504ed0282d⟩,
  ⟨(15858, 14352, 2), 17, 0x25850d0b4816222771a29⟩,
  ⟨(15858, 14352, 3), 17, 0x3348b834882096281505⟩,
  ⟨(15858, 14352, 4), 17, 0x1010d0d82605806072b487⟩,
  ⟨(15858, 14352, 5), 17, 0x7240105120a2a0814854d⟩,
  ⟨(15858, 14352, 6), 17, 0xa2340d391a72a481404f0⟩,
  ⟨(15858, 14352, 7), 17, 0x2305300c0818a58a7ad88⟩,
  ⟨(15858, 14352, 9), 17, 0xd10d2d821a5685aa2c08a⟩,
  ⟨(15858, 14352, 10), 17, 0x1010d0d825a33855001c30⟩
]

private theorem aPrefixPointWords85_checked : aPrefixPointWords85.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords86 : List CosetSolutionWord := [
  ⟨(15858, 30336, 8), 17, 0x10385a711c3012e0d310f0⟩,
  ⟨(15858, 30336, 11), 17, 0x304a92c04601110219a7⟩,
  ⟨(15858, 35352, 0), 17, 0x25b629885c6728245b428⟩,
  ⟨(15858, 35352, 2), 17, 0xa68e0438170140872c148⟩,
  ⟨(15858, 35352, 4), 17, 0x10508686c1300283004027⟩,
  ⟨(15858, 35352, 7), 17, 0x780da4500cd1348a2b4e9⟩,
  ⟨(15858, 35352, 8), 17, 0x10385a711c301260d410f0⟩,
  ⟨(15858, 35352, 9), 17, 0xd388696c10d01c2d0342a⟩,
  ⟨(15858, 37393, 1), 17, 0x4056d0b48172dea625e6⟩,
  ⟨(15858, 37393, 2), 17, 0xd014cd82e053854d11c2d⟩,
  ⟨(15858, 37393, 3), 17, 0x244089834862012068cc3⟩,
  ⟨(15858, 37393, 4), 17, 0xa24050392071ac81304ed⟩,
  ⟨(15858, 37393, 5), 17, 0x100156d81a038060a1b48a⟩,
  ⟨(15858, 37393, 6), 17, 0xd014cd82da3685a71c087⟩,
  ⟨(15858, 37393, 7), 17, 0x100156d819a5504f012830⟩,
  ⟨(15858, 37393, 9), 17, 0x72344d511aa1988158550⟩
]

private theorem aPrefixPointWords86_checked : aPrefixPointWords86.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords87 : List CosetSolutionWord := [
  ⟨(15858, 37393, 10), 17, 0x484d00c081799c78a1cb⟩,
  ⟨(15888, 8153, 1), 17, 0x8034c25b409136046c109⟩,
  ⟨(15888, 8153, 2), 17, 0x4314e43b4492ae0669121⟩,
  ⟨(15888, 8153, 3), 17, 0x8184cd22ced5816583487⟩,
  ⟨(15888, 8153, 4), 17, 0x45960150da90ada60b406⟩,
  ⟨(15888, 8153, 5), 17, 0x2338914bce9811a45b531⟩,
  ⟨(15888, 8153, 8), 17, 0x2485a9834868310c0bd6f⟩,
  ⟨(15888, 8153, 10), 17, 0x9034c35b408112080910d⟩,
  ⟨(15888, 8153, 11), 17, 0x2411a88342b8312c23ccf⟩,
  ⟨(15932, 8132, 2), 17, 0x9825a1504e572988791ea⟩,
  ⟨(15932, 8132, 5), 17, 0x80350159da88156254060⟩,
  ⟨(15932, 8132, 8), 17, 0x411a88342b8312c23ccf⟩,
  ⟨(15932, 8132, 9), 17, 0xd51510328291c10d44088⟩,
  ⟨(15932, 8132, 11), 17, 0x485a9834868310c0bd6f⟩,
  ⟨(15932, 26468, 2), 16, 0x314cd491414810253460⟩,
  ⟨(16080, 18473, 10), 16, 0x40d1059141588c0540a2⟩
]

private theorem aPrefixPointWords87_checked : aPrefixPointWords87.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart10 : List CosetSolutionWord :=
  aPrefixPointWords80 ++
  aPrefixPointWords81 ++
  aPrefixPointWords82 ++
  aPrefixPointWords83 ++
  aPrefixPointWords84 ++
  aPrefixPointWords85 ++
  aPrefixPointWords86 ++
  aPrefixPointWords87

theorem aPrefixPointWordsPart10_checked : aPrefixPointWordsPart10.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart10,
    aPrefixPointWords80_checked,
    aPrefixPointWords81_checked,
    aPrefixPointWords82_checked,
    aPrefixPointWords83_checked,
    aPrefixPointWords84_checked,
    aPrefixPointWords85_checked,
    aPrefixPointWords86_checked,
    aPrefixPointWords87_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
