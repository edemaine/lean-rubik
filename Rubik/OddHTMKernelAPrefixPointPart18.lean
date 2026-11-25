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

def aPrefixPointWords144 : List CosetSolutionWord := [
  ⟨(29850, 4820, 0), 17, 0xd3860a1a82d11881584ed⟩,
  ⟨(29850, 14993, 0), 16, 0x408c2540c53142769886⟩,
  ⟨(29850, 14993, 3), 17, 0x8121aa2a0a6285503050a⟩,
  ⟨(29850, 14993, 4), 17, 0x1010ccd82e005055012830⟩,
  ⟨(29850, 14993, 5), 17, 0x81184a818a61848a82e0b⟩,
  ⟨(29850, 14993, 6), 17, 0x8121aa2a0a61848a82e0b⟩,
  ⟨(29850, 14993, 8), 17, 0x81184a818a6285503050a⟩,
  ⟨(29850, 14993, 9), 17, 0xd10d6d819a0384ed11c2d⟩,
  ⟨(29850, 30353, 0), 17, 0x10385aa2a83002081484f0⟩,
  ⟨(29850, 32276, 0), 17, 0x601a0a1986819e070ada9⟩,
  ⟨(29850, 32276, 3), 17, 0x601a0a198681854d404ca⟩,
  ⟨(29850, 32276, 4), 16, 0x300d050cc340c2a6a5a9⟩,
  ⟨(29850, 32276, 5), 17, 0x100152d82202384f001c30⟩,
  ⟨(29850, 32276, 6), 17, 0xd0150d825a25054d0282d⟩,
  ⟨(29850, 32276, 9), 17, 0x601a0a19868184f03ada9⟩,
  ⟨(29850, 32276, 11), 17, 0x60200a6a0681854d404ca⟩
]

private theorem aPrefixPointWords144_checked : aPrefixPointWords144.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords145 : List CosetSolutionWord := [
  ⟨(30120, 4596, 0), 17, 0x7134cd8240a2a9a068e05⟩,
  ⟨(30120, 4596, 1), 17, 0x9219a96a60280d6068d46⟩,
  ⟨(30120, 4596, 2), 16, 0x8ade709e29780cd34130⟩,
  ⟨(30120, 4596, 3), 17, 0x60a42d311a0410e3340aa⟩,
  ⟨(30120, 4596, 5), 17, 0x115bce13c52f019a748510⟩,
  ⟨(30120, 4596, 7), 17, 0x115bce13c52f02c2850510⟩,
  ⟨(30120, 4596, 9), 16, 0x516058204d2188a6ac48⟩,
  ⟨(30120, 4596, 11), 17, 0x115bce13c52f02c2b69d70⟩,
  ⟨(30120, 14669, 4), 17, 0xd185450a4080402b2b44b⟩,
  ⟨(30120, 14669, 5), 17, 0x669c8b6ac0a2b40629d4d⟩,
  ⟨(30120, 14669, 8), 17, 0x103160450ce28206150525⟩,
  ⟨(30120, 17912, 2), 17, 0x2220482a86614090591a8⟩,
  ⟨(30120, 17912, 3), 17, 0x8140cd5910450cc050c10⟩,
  ⟨(30120, 17912, 5), 17, 0x911c498246822c8d82605⟩,
  ⟨(30120, 17912, 7), 17, 0xb29a0821ca911a086ac30⟩,
  ⟨(30120, 17912, 8), 17, 0x3388e140c501357051170⟩
]

private theorem aPrefixPointWords145_checked : aPrefixPointWords145.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords146 : List CosetSolutionWord := [
  ⟨(30120, 17912, 9), 17, 0x43b4a821d24688cd1b406⟩,
  ⟨(30120, 17912, 11), 17, 0x2221c989deb7120434028⟩,
  ⟨(30120, 36171, 4), 17, 0x4b606705aa7920453141⟩,
  ⟨(30140, 30431, 4), 17, 0x7809a5540d01a4862b564⟩,
  ⟨(30140, 30431, 10), 17, 0x121c50124a7034676ac88⟩,
  ⟨(30140, 30431, 11), 17, 0x22a8701a00a2b44a6ae08⟩,
  ⟨(30240, 34264, 0), 17, 0x44081392080381013009⟩,
  ⟨(30240, 34264, 1), 17, 0x61a08d58564694c14a00d⟩,
  ⟨(30240, 34264, 2), 17, 0x61a08d58564695223b4ed⟩,
  ⟨(30240, 34264, 3), 17, 0x4c081506092b8b01b0a8⟩,
  ⟨(30482, 2806, 5), 17, 0x248486611aa611a4538e4⟩,
  ⟨(30482, 2806, 9), 17, 0x23360b0348a6c04d0b4e3⟩,
  ⟨(30482, 2806, 11), 17, 0x248486611a15454d505e7⟩,
  ⟨(30482, 25435, 1), 17, 0x6125a5588b04b428805a0⟩,
  ⟨(30482, 25435, 4), 17, 0xa040061a84d19e0722e06⟩,
  ⟨(30482, 25435, 8), 17, 0x602601598868150331501⟩
]

private theorem aPrefixPointWords146_checked : aPrefixPointWords146.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords147 : List CosetSolutionWord := [
  ⟨(30482, 25435, 10), 17, 0xa040061a84d1a9aa2182b⟩,
  ⟨(30482, 36666, 0), 17, 0x5388e448c4d1413039130⟩,
  ⟨(30482, 36666, 10), 17, 0x5388e448c4d141613b570⟩,
  ⟨(30484, 24216, 2), 17, 0x22de6792287a88d30609⟩,
  ⟨(30484, 24216, 6), 17, 0x22da1411aa2ac702a4a8⟩,
  ⟨(30489, 29838, 0), 17, 0xc2a98a0b624331e53092e⟩,
  ⟨(30489, 29838, 3), 17, 0x25b4e2594e18220a1a00b⟩,
  ⟨(30489, 29838, 8), 17, 0x25b4e2315416a5a71a40b⟩,
  ⟨(30489, 29838, 10), 17, 0x340cd540817adca8a588⟩,
  ⟨(30489, 29838, 11), 17, 0xa094c912e04805423b560⟩,
  ⟨(30498, 8883, 1), 16, 0x50da36981022c2a818a6⟩,
  ⟨(30498, 8883, 2), 17, 0xe4b0e13b96c00510490d0⟩,
  ⟨(30498, 8883, 4), 17, 0x21a8701a00a2b44a69829⟩,
  ⟨(30498, 8883, 8), 17, 0xd510e238a096c104509a2⟩,
  ⟨(30498, 8883, 9), 17, 0x901c8d82a0330d0d4c170⟩,
  ⟨(30498, 8883, 10), 17, 0xe4b0e13b96c1220654170⟩
]

private theorem aPrefixPointWords147_checked : aPrefixPointWords147.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords148 : List CosetSolutionWord := [
  ⟨(30498, 12794, 0), 17, 0x91a1a621c6b021ab22090⟩,
  ⟨(30498, 12794, 2), 17, 0x3688e401c0b69530309a6⟩,
  ⟨(30498, 12794, 7), 17, 0x71a87030201590e1824a6⟩,
  ⟨(30498, 12794, 10), 17, 0x5380e13140d0410153510⟩,
  ⟨(30498, 12794, 11), 17, 0x22e2672988885a14b48b⟩,
  ⟨(30498, 19043, 1), 17, 0x8504c2688e2405a0508ed⟩,
  ⟨(30498, 19043, 2), 17, 0xb69c866a46a1346814147⟩,
  ⟨(30498, 19043, 9), 17, 0xf03d500284f4b95121c31⟩,
  ⟨(30498, 19043, 11), 17, 0xa824b039605434e33350d⟩,
  ⟨(30498, 31736, 4), 17, 0x24048902a01801b0385a3⟩,
  ⟨(30498, 31736, 5), 17, 0x230489711a7711a43b144⟩,
  ⟨(30498, 31736, 6), 17, 0x25b608605a7606013c4e4⟩,
  ⟨(30503, 16696, 2), 16, 0x30af385e36405038da5⟩,
  ⟨(30503, 16696, 4), 17, 0xe2b88e130a1610e454431⟩,
  ⟨(30503, 16696, 5), 17, 0xf041458962154541890f0⟩,
  ⟨(30503, 16696, 8), 17, 0x11141427008f229876a9c4⟩
]

private theorem aPrefixPointWords148_checked : aPrefixPointWords148.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords149 : List CosetSolutionWord := [
  ⟨(30503, 16696, 10), 16, 0x389c08098381cad0a867⟩,
  ⟨(30503, 24217, 0), 17, 0xa69124540700ac2d40522⟩,
  ⟨(30503, 24217, 1), 17, 0x341704922961dcb8ac2b⟩,
  ⟨(30503, 24217, 2), 17, 0x2511a68348d2ac6d02047⟩,
  ⟨(30503, 24217, 5), 17, 0xb1a9101c0c0496098188a⟩,
  ⟨(30503, 24217, 8), 17, 0x8810c3809100c08b0a4ad⟩,
  ⟨(30503, 29833, 1), 17, 0x2591513314431207725eb⟩,
  ⟨(30503, 29833, 4), 17, 0x538130308ca128a768921⟩,
  ⟨(30503, 29833, 5), 17, 0x2591515b0e15860a721eb⟩,
  ⟨(30503, 31649, 3), 17, 0x44b4661a60534090240ad⟩,
  ⟨(30503, 31649, 6), 17, 0x239215b96772a0e0bd01⟩,
  ⟨(30503, 31649, 8), 17, 0x8694e153470590466a209⟩,
  ⟨(30503, 31649, 9), 17, 0x55404801c661360969c8d⟩,
  ⟨(30503, 31649, 10), 17, 0x68153030a091a6098248d⟩,
  ⟨(30503, 31649, 11), 17, 0x2234ec2b82c1b1646a121⟩,
  ⟨(30503, 40168, 0), 17, 0x3534ab19ca90248d090ed⟩
]

private theorem aPrefixPointWords149_checked : aPrefixPointWords149.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords150 : List CosetSolutionWord := [
  ⟨(30503, 40168, 2), 17, 0x768609800c25b44769d62⟩,
  ⟨(30503, 40168, 4), 17, 0x619890298290120122090⟩,
  ⟨(30503, 40168, 8), 17, 0x4691425156d221445900d⟩,
  ⟨(30503, 40168, 10), 17, 0x43c16809c6921c481c00d⟩,
  ⟨(30528, 2959, 0), 17, 0x811a02815254820580943⟩,
  ⟨(30528, 2959, 2), 17, 0xe3c14083543601e96a82f⟩,
  ⟨(30528, 2959, 3), 17, 0x628510224f0489238348a⟩,
  ⟨(30528, 2959, 4), 17, 0xb141054c046011ab6c16d⟩,
  ⟨(30528, 2959, 5), 17, 0x3342683428838ce24531⟩,
  ⟨(30528, 2959, 6), 17, 0x5b48b834898396e0c511⟩,
  ⟨(30528, 2959, 7), 17, 0x3120b206088396e0c511⟩,
  ⟨(30528, 2959, 8), 17, 0x3342b20609838ce24531⟩,
  ⟨(30528, 2959, 9), 17, 0x2829e1684f13102b69c31⟩,
  ⟨(30528, 2959, 11), 17, 0x5b486206088396e0c511⟩,
  ⟨(30572, 2332, 1), 17, 0x36806f234ef3048b82831⟩,
  ⟨(30572, 2332, 2), 17, 0xb6a9a0691b04c14d1a467⟩
]

private theorem aPrefixPointWords150_checked : aPrefixPointWords150.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords151 : List CosetSolutionWord := [
  ⟨(30572, 2332, 5), 17, 0xa18a0568170025a61c0ca⟩,
  ⟨(30572, 2332, 7), 17, 0x681e00811b0434f01a067⟩,
  ⟨(30572, 2332, 8), 17, 0x9034034c12230a0280205⟩,
  ⟨(30572, 2332, 9), 17, 0x33a84b1b40812c246a60b⟩,
  ⟨(30572, 7956, 0), 17, 0x61400808d45022060b56d⟩,
  ⟨(30572, 7956, 3), 17, 0x8022096912d50964121a9⟩,
  ⟨(30572, 7956, 5), 17, 0xd504c122c4a0b4b054027⟩,
  ⟨(30572, 7956, 10), 17, 0xd505012240d390e36a9a7⟩,
  ⟨(30572, 13356, 1), 17, 0x6988b819a7208c351500⟩,
  ⟨(30572, 13356, 2), 17, 0xd391012240a0c06d54027⟩,
  ⟨(30572, 13356, 3), 17, 0x81a06219aa08d6238125⟩,
  ⟨(30572, 13356, 4), 17, 0xd391012240a0c06d3b48a⟩,
  ⟨(30572, 13356, 5), 16, 0x4b54d1402a4354d298aa⟩,
  ⟨(30572, 13356, 6), 16, 0x440f0134274c0f02acaa⟩,
  ⟨(30572, 13356, 7), 17, 0x1051121220070b4703b427⟩,
  ⟨(30572, 13356, 8), 17, 0xb1a00d30d6d2b40481104⟩
]

private theorem aPrefixPointWords151_checked : aPrefixPointWords151.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart18 : List CosetSolutionWord :=
  aPrefixPointWords144 ++
  aPrefixPointWords145 ++
  aPrefixPointWords146 ++
  aPrefixPointWords147 ++
  aPrefixPointWords148 ++
  aPrefixPointWords149 ++
  aPrefixPointWords150 ++
  aPrefixPointWords151

theorem aPrefixPointWordsPart18_checked : aPrefixPointWordsPart18.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart18,
    aPrefixPointWords144_checked,
    aPrefixPointWords145_checked,
    aPrefixPointWords146_checked,
    aPrefixPointWords147_checked,
    aPrefixPointWords148_checked,
    aPrefixPointWords149_checked,
    aPrefixPointWords150_checked,
    aPrefixPointWords151_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
