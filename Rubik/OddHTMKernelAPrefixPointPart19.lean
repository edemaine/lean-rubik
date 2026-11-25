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

def aPrefixPointWords152 : List CosetSolutionWord := [
  ⟨(30572, 13356, 9), 17, 0x1051121220070b4705408a⟩,
  ⟨(30572, 13356, 10), 17, 0x881e0269d445c14d02c07⟩,
  ⟨(30572, 13356, 11), 17, 0x6adab22e0a208c351500⟩,
  ⟨(30572, 36561, 0), 17, 0xb6a04614068299a8510f0⟩,
  ⟨(30572, 37315, 3), 17, 0xf595e0802034c54f390ed⟩,
  ⟨(30572, 40099, 10), 17, 0x111340f29da312e080a5aa⟩,
  ⟨(30572, 40103, 2), 17, 0x82ada26ac6612824490e9⟩,
  ⟨(30572, 40103, 3), 17, 0x981808034a61994d4114d⟩,
  ⟨(30572, 40103, 5), 17, 0x929a028186b128244b4e9⟩,
  ⟨(30647, 36345, 1), 17, 0xb2c16438d045893059a0b⟩,
  ⟨(30647, 36345, 9), 17, 0xb12010488c122a062346a⟩,
  ⟨(30842, 12540, 0), 17, 0x5301653950369d6d82c69⟩,
  ⟨(30842, 14265, 1), 17, 0x811a90a09040d2568d63⟩,
  ⟨(30842, 14265, 5), 17, 0x10134691b4e5694266982a⟩,
  ⟨(30842, 14265, 6), 17, 0xb6812d589a90112d5c10d⟩,
  ⟨(30842, 14265, 8), 17, 0x681d6358e02480c443424⟩
]

private theorem aPrefixPointWords152_checked : aPrefixPointWords152.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords153 : List CosetSolutionWord := [
  ⟨(30842, 14265, 11), 17, 0x811a8821a448d2568d63⟩,
  ⟨(30842, 17451, 0), 17, 0x34890350d656a90d820a6⟩,
  ⟨(30842, 19646, 2), 17, 0x2811a60ac90594c369505⟩,
  ⟨(30842, 19646, 4), 17, 0x10034a62b54368c296a427⟩,
  ⟨(30842, 19646, 8), 17, 0x2811ab82da4314c369505⟩,
  ⟨(30842, 19646, 9), 17, 0x8688cd401a6110cd4416d⟩,
  ⟨(30842, 19646, 11), 17, 0x98290541600309245b424⟩,
  ⟨(31032, 34121, 1), 17, 0x80416334009111a909130⟩,
  ⟨(31032, 34121, 3), 17, 0x91857021950300c56c08a⟩,
  ⟨(31032, 34121, 6), 17, 0x233c2c4b8e9686015c12c⟩,
  ⟨(31032, 34121, 7), 17, 0x45954454048299ab81101⟩,
  ⟨(31032, 34121, 8), 17, 0x2406088348b6c5310b8ce⟩,
  ⟨(31032, 34121, 9), 17, 0x4315a138e0809a0b0c00b⟩,
  ⟨(31032, 34121, 10), 17, 0x90416234008136046c109⟩,
  ⟨(31032, 34121, 11), 17, 0x249209834266c5112396e⟩,
  ⟨(31220, 7260, 0), 17, 0x223d6d0a9e6629ea0b10f⟩
]

private theorem aPrefixPointWords153_checked : aPrefixPointWords153.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords154 : List CosetSolutionWord := [
  ⟨(31220, 7260, 1), 17, 0x103850d8240a2340c79191⟩,
  ⟨(31220, 7260, 2), 17, 0x62a82d4b4e3482012408a⟩,
  ⟨(31220, 7260, 4), 17, 0x2541c67a6278b48e3452e⟩,
  ⟨(31220, 7260, 5), 17, 0xb29dab68543402012408a⟩,
  ⟨(31220, 7260, 6), 17, 0x458510520901984a13426⟩,
  ⟨(31220, 7260, 7), 17, 0xb29c3044143402012408a⟩,
  ⟨(31220, 7260, 8), 16, 0x220b0509453095022c50⟩,
  ⟨(31220, 7260, 10), 17, 0xd2a601440682249058923⟩,
  ⟨(31220, 18959, 3), 17, 0xa811702c027134c45848b⟩,
  ⟨(31220, 18959, 5), 17, 0x8140ed5220151565829a7⟩,
  ⟨(31220, 35835, 0), 17, 0x1595443b468010cd5b4cd⟩,
  ⟨(31220, 35835, 8), 17, 0x1314e454069010c1304cd⟩,
  ⟨(31220, 37319, 2), 17, 0x929a028186b11c244c16d⟩,
  ⟨(31250, 2233, 3), 17, 0x234081506092b8b01b0ab⟩,
  ⟨(31250, 2233, 8), 17, 0x25c081385ab1c46d2bc66⟩,
  ⟨(31274, 20399, 10), 17, 0x70c16d541633c06f5b531⟩
]

private theorem aPrefixPointWords154_checked : aPrefixPointWords154.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords155 : List CosetSolutionWord := [
  ⟨(31274, 22428, 4), 17, 0x1781a288d43125a60ac90⟩,
  ⟨(31274, 22428, 7), 17, 0x5410e5504c5026078110d⟩,
  ⟨(31281, 2905, 1), 17, 0x6a1c2611c06242d304f0⟩,
  ⟨(31281, 2905, 2), 17, 0x6a8ab1c0a91b48669970⟩,
  ⟨(31281, 2905, 3), 17, 0xb0a0046a4aa8054580924⟩,
  ⟨(31281, 2905, 4), 17, 0x6a1c2611c06220159150⟩,
  ⟨(31281, 2905, 5), 17, 0x6a848034460402681c87⟩,
  ⟨(31281, 2905, 6), 17, 0x70c0503a44d2280d50921⟩,
  ⟨(31281, 2905, 8), 17, 0x1019a00481ab12428819a4⟩,
  ⟨(31281, 2905, 11), 16, 0x3542401a230201410f0⟩,
  ⟨(31281, 7368, 1), 17, 0x253203605c5641100aa01⟩,
  ⟨(31281, 7368, 2), 17, 0x6185a434144696060246a⟩,
  ⟨(31281, 7368, 7), 17, 0xb815055b4681b42809da8⟩,
  ⟨(31281, 18391, 0), 17, 0xc229a40b5044452458622⟩,
  ⟨(31281, 18391, 10), 17, 0x55404e2c06c2b48680541⟩,
  ⟨(31281, 39271, 0), 17, 0x68202a098902c0e26ac87⟩
]

private theorem aPrefixPointWords155_checked : aPrefixPointWords155.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords156 : List CosetSolutionWord := [
  ⟨(31284, 30045, 10), 17, 0x11041207008e235e453164⟩,
  ⟨(31284, 38493, 4), 17, 0x102a007688cd804c468466⟩,
  ⟨(31284, 38493, 8), 17, 0xf1346a681a453c8a1ad04⟩,
  ⟨(31284, 38493, 10), 17, 0x14b4c35186a2b4e081164⟩,
  ⟨(31290, 4012, 7), 17, 0x5311423850312e0a690d0⟩,
  ⟨(31290, 4012, 11), 17, 0x531142385031182a24170⟩,
  ⟨(31290, 9009, 5), 17, 0x1002da71a4a71404d3b608⟩,
  ⟨(31295, 30856, 10), 17, 0x3540ab1a8092b60681c8d⟩,
  ⟨(31295, 37217, 9), 17, 0x100a4813c123434a919866⟩,
  ⟨(31295, 37217, 10), 17, 0x768568685054960b1a4ad⟩,
  ⟨(31295, 37217, 11), 17, 0x7480e4309104b48a0a866⟩,
  ⟨(31634, 13358, 1), 17, 0xf298300a07114124819ab⟩,
  ⟨(31634, 18153, 2), 17, 0x111a4300acaf040c4825a8⟩,
  ⟨(31634, 30940, 1), 17, 0x4588e43b409021a922c8d⟩,
  ⟨(31634, 30940, 2), 17, 0x28112469a0d020aa19806⟩,
  ⟨(31634, 30940, 3), 17, 0x33a86b140a81ac2482026⟩
]

private theorem aPrefixPointWords156_checked : aPrefixPointWords156.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords157 : List CosetSolutionWord := [
  ⟨(31634, 30940, 4), 17, 0x43094454008020886ac2d⟩,
  ⟨(31634, 30940, 5), 17, 0x4589a721c09021a86988d⟩,
  ⟨(31634, 30940, 7), 17, 0x4589a721c09021a922c8d⟩,
  ⟨(31634, 30940, 8), 17, 0x4588e43b409021a86988d⟩,
  ⟨(31634, 30940, 11), 17, 0x430a0a22808020886ac2d⟩,
  ⟨(31634, 40099, 1), 17, 0x810c46a5b012c672a449⟩,
  ⟨(31634, 40099, 2), 17, 0x4401445344612da62208d⟩,
  ⟨(31634, 40099, 3), 17, 0x53a8a80406b2a02482c29⟩,
  ⟨(31634, 40099, 4), 17, 0x4401aa228461188b2208d⟩,
  ⟨(31634, 40099, 5), 17, 0x4480e43c04b12c8b6a02d⟩,
  ⟨(31634, 40099, 8), 17, 0x44820721c4b12c8b6a02d⟩,
  ⟨(31634, 40099, 10), 17, 0x4401aa2284612da62208d⟩,
  ⟨(31634, 40099, 11), 17, 0x440144534461188b2208d⟩,
  ⟨(31920, 29444, 0), 17, 0x243ced23a0a0920a0b8c1⟩,
  ⟨(31920, 29444, 4), 17, 0x2300e4534043c08a68901⟩,
  ⟨(31920, 29444, 9), 17, 0x1335253a41019da380501⟩
]

private theorem aPrefixPointWords157_checked : aPrefixPointWords157.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords158 : List CosetSolutionWord := [
  ⟨(31920, 33476, 0), 17, 0xd1188b09c70326043ac25⟩,
  ⟨(31920, 33476, 1), 17, 0x230144814278342769501⟩,
  ⟨(31920, 33476, 2), 17, 0x11034a7689a43c4872c126⟩,
  ⟨(31920, 33476, 3), 17, 0x243d4d0ba0709207238c1⟩,
  ⟨(31920, 33476, 4), 17, 0xa806028180a2406a29e06⟩,
  ⟨(31920, 33476, 5), 17, 0x2315448022c23d8450101⟩,
  ⟨(31920, 33476, 8), 17, 0x11034a7689a43c4872a4c1⟩,
  ⟨(31920, 33476, 10), 16, 0x804e569945505a281c68⟩,
  ⟨(31920, 33476, 11), 17, 0x100c14282145505a281c68⟩,
  ⟨(31940, 10080, 0), 16, 0x500c35150080a0150150⟩,
  ⟨(31940, 10080, 6), 17, 0x1051130490c1409a469c47⟩,
  ⟨(31940, 10080, 7), 17, 0x801c671214469d4351540⟩,
  ⟨(31940, 10080, 9), 17, 0x2282d5208d2987002447⟩,
  ⟨(31940, 24222, 3), 17, 0x5b561434082a86602c86⟩,
  ⟨(31940, 24222, 10), 17, 0x23054e3454d224877a586⟩,
  ⟨(31940, 29838, 1), 17, 0x6625e22a6011b4e23bc4e⟩
]

private theorem aPrefixPointWords158_checked : aPrefixPointWords158.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords159 : List CosetSolutionWord := [
  ⟨(31940, 29838, 5), 17, 0x2311515b0e15860a721e6⟩,
  ⟨(31940, 29838, 6), 17, 0x4440861c0488060458525⟩,
  ⟨(31940, 29838, 8), 17, 0x24354248cf04c02a29808⟩,
  ⟨(31940, 29838, 9), 17, 0x24354240d4182e072ac08⟩,
  ⟨(31940, 29838, 10), 17, 0x8535100acab685a538468⟩,
  ⟨(31940, 29838, 11), 17, 0x432408298a601200834c3⟩,
  ⟨(31940, 32287, 0), 17, 0x81984d38d6d4952d38564⟩,
  ⟨(31940, 32287, 2), 17, 0xb6950d589a81a4898202d⟩,
  ⟨(31940, 32287, 3), 16, 0x32602584e5414e02c06d⟩,
  ⟨(31940, 32287, 6), 17, 0x64c0080a86b1a843815b0⟩,
  ⟨(31940, 32287, 11), 17, 0xd49561808d03b4e458da5⟩,
  ⟨(31940, 35760, 1), 17, 0x44406b1a1a5595a13aa01⟩,
  ⟨(31940, 35760, 5), 17, 0x44406b1a1a5595a1690ea⟩,
  ⟨(31940, 35760, 9), 17, 0x2486016a02d48cc250103⟩,
  ⟨(31940, 35760, 11), 17, 0x33c0a61a8a802090090ed⟩,
  ⟨(32472, 19851, 0), 17, 0x5b60871c8d38621829ca⟩
]

private theorem aPrefixPointWords159_checked : aPrefixPointWords159.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart19 : List CosetSolutionWord :=
  aPrefixPointWords152 ++
  aPrefixPointWords153 ++
  aPrefixPointWords154 ++
  aPrefixPointWords155 ++
  aPrefixPointWords156 ++
  aPrefixPointWords157 ++
  aPrefixPointWords158 ++
  aPrefixPointWords159

theorem aPrefixPointWordsPart19_checked : aPrefixPointWordsPart19.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart19,
    aPrefixPointWords152_checked,
    aPrefixPointWords153_checked,
    aPrefixPointWords154_checked,
    aPrefixPointWords155_checked,
    aPrefixPointWords156_checked,
    aPrefixPointWords157_checked,
    aPrefixPointWords158_checked,
    aPrefixPointWords159_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
