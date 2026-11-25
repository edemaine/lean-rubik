module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords8_0 : List CosetSolutionWord := [
  ⟨(182, 39943, 5), 7, 0x1e0433429⟩,
  ⟨(705, 11065, 10), 7, 0x21a14c089⟩,
  ⟨(801, 15191, 4), 7, 0x11616a429⟩,
  ⟨(1475, 4472, 2), 7, 0x4124819a6⟩,
  ⟨(1475, 34645, 3), 8, 0x304c481d70⟩,
  ⟨(1475, 34645, 8), 8, 0x3050a0b530⟩,
  ⟨(1709, 3105, 1), 7, 0x6044c0ed⟩,
  ⟨(2158, 13413, 7), 8, 0x390f00a1a7⟩,
  ⟨(2455, 10731, 10), 8, 0x21d4d0988a⟩,
  ⟨(2464, 30218, 7), 7, 0x5a443509⟩,
  ⟨(2615, 13759, 4), 7, 0x402d33504⟩,
  ⟨(3054, 19709, 6), 8, 0x534888050a⟩,
  ⟨(3687, 1397, 11), 8, 0x3ac890b4d0⟩,
  ⟨(4560, 3930, 10), 7, 0x2c2431150⟩,
  ⟨(4853, 25941, 11), 7, 0x260149209⟩,
  ⟨(5008, 17014, 6), 8, 0x91a45b4cb⟩,
  ⟨(5432, 10395, 2), 7, 0x6044c0cb⟩,
  ⟨(5621, 17188, 7), 8, 0x6912d3c0c9⟩,
  ⟨(5629, 17189, 7), 8, 0x3aa013282a⟩,
  ⟨(5821, 35565, 6), 7, 0x408880487⟩,
  ⟨(6892, 4714, 5), 7, 0x10cd310c4⟩,
  ⟨(7223, 13129, 1), 7, 0x260143488⟩,
  ⟨(7223, 13129, 7), 7, 0x2090405a9⟩,
  ⟨(7223, 13129, 11), 7, 0x20904b488⟩,
  ⟨(7346, 11199, 7), 8, 0x405046a144⟩,
  ⟨(7346, 11199, 8), 8, 0x4b51021d24⟩,
  ⟨(7346, 11199, 10), 7, 0x25a90c0c4⟩,
  ⟨(7453, 36285, 7), 8, 0x81110090ed⟩,
  ⟨(7659, 26721, 5), 8, 0x3c086684ca⟩,
  ⟨(9233, 36284, 0), 7, 0x342b69c2d⟩,
  ⟨(9968, 34103, 10), 7, 0x5a443550⟩,
  ⟨(10280, 27189, 2), 8, 0x390ed09a07⟩
]

private theorem aPrefixWords8_0_checked : aPrefixWords8_0.all (CosetSolutionWord.check [] 8) = true := by
  decide +kernel

theorem aPrefixWords8_0_sound (c : Fin 40320) :
    RowSound 8 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords8_0 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords8_0_checked c

def aPrefixWords8_1 : List CosetSolutionWord := [
  ⟨(10496, 28294, 3), 7, 0x342622a01⟩,
  ⟨(11906, 1977, 9), 7, 0x40890b607⟩,
  ⟨(11922, 1977, 6), 8, 0x91a45b509⟩,
  ⟨(12036, 39930, 4), 8, 0x21d2482488⟩,
  ⟨(12373, 28687, 3), 8, 0x21921699a7⟩,
  ⟨(12443, 30019, 1), 7, 0x117022429⟩,
  ⟨(12443, 30019, 11), 7, 0x10c1825a8⟩,
  ⟨(14760, 33986, 0), 8, 0x335213282d⟩,
  ⟨(16143, 15031, 3), 7, 0x342b6a890⟩,
  ⟨(17258, 27515, 1), 7, 0x22080b564⟩,
  ⟨(17258, 27515, 5), 8, 0x484ca804c4⟩,
  ⟨(17258, 27515, 8), 8, 0x4412d22144⟩,
  ⟨(18340, 6897, 4), 8, 0x21d2482489⟩,
  ⟨(20606, 26473, 8), 8, 0x8282a0a1aa⟩,
  ⟨(21420, 10977, 9), 8, 0x21d646ac8b⟩,
  ⟨(21559, 36753, 6), 7, 0x29a444026⟩,
  ⟨(22029, 13412, 0), 7, 0x402682830⟩,
  ⟨(22071, 11387, 7), 8, 0x329a8240cd⟩,
  ⟨(22071, 11387, 11), 7, 0x2429240cd⟩,
  ⟨(22362, 21915, 9), 8, 0x385ab240ca⟩,
  ⟨(22516, 24803, 1), 7, 0x260143489⟩,
  ⟨(22516, 24803, 11), 7, 0x20904b489⟩,
  ⟨(24111, 34791, 11), 7, 0x202823570⟩,
  ⟨(24470, 4946, 5), 8, 0x3c086684eb⟩,
  ⟨(24470, 35927, 6), 8, 0x5348b804eb⟩,
  ⟨(24996, 7487, 6), 8, 0x22e043ac88⟩,
  ⟨(25943, 20193, 1), 7, 0x117022428⟩,
  ⟨(25943, 20193, 9), 7, 0x10c182028⟩,
  ⟨(26167, 1785, 4), 7, 0x1d500a08a⟩,
  ⟨(26176, 1784, 7), 8, 0x6912d540c9⟩,
  ⟨(26176, 37664, 5), 8, 0x9204340cb⟩,
  ⟨(26765, 8023, 3), 8, 0x2216182207⟩
]

private theorem aPrefixWords8_1_checked : aPrefixWords8_1.all (CosetSolutionWord.check [] 8) = true := by
  decide +kernel

theorem aPrefixWords8_1_sound (c : Fin 40320) :
    RowSound 8 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords8_1 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords8_1_checked c

def aPrefixWords8_2 : List CosetSolutionWord := [
  ⟨(27703, 3330, 6), 7, 0x29a44402b⟩,
  ⟨(28133, 19605, 7), 8, 0x510ed22e07⟩,
  ⟨(28308, 37263, 10), 7, 0x21a14c088⟩,
  ⟨(28308, 37263, 11), 7, 0x21a1411a9⟩,
  ⟨(28739, 4827, 11), 7, 0x11616a209⟩,
  ⟨(29409, 12127, 9), 7, 0x34305c124⟩,
  ⟨(29451, 360, 9), 7, 0x11305b48d⟩,
  ⟨(31567, 23851, 1), 8, 0x21d500ac87⟩,
  ⟨(31576, 6282, 2), 7, 0x6044c109⟩,
  ⟨(31612, 1030, 5), 7, 0x202981161⟩,
  ⟨(32308, 3373, 8), 7, 0x342621da4⟩,
  ⟨(32308, 8494, 2), 8, 0x690d032e04⟩,
  ⟨(32700, 23408, 6), 7, 0x2428690c1⟩,
  ⟨(33368, 765, 11), 7, 0x21a1411a8⟩,
  ⟨(33843, 13159, 8), 8, 0x5348851209⟩,
  ⟨(33843, 18574, 5), 7, 0x1e0433428⟩,
  ⟨(35247, 26479, 3), 7, 0x402681c8d⟩,
  ⟨(35710, 38033, 7), 7, 0x2090405a8⟩,
  ⟨(38100, 4565, 8), 7, 0x402b22a04⟩,
  ⟨(38812, 38354, 1), 8, 0x22e04484eb⟩,
  ⟨(39005, 38227, 7), 7, 0x5a4434cb⟩,
  ⟨(39570, 24743, 5), 8, 0x920434109⟩
]

private theorem aPrefixWords8_2_checked : aPrefixWords8_2.all (CosetSolutionWord.check [] 8) = true := by
  decide +kernel

theorem aPrefixWords8_2_sound (c : Fin 40320) :
    RowSound 8 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords8_2 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords8_2_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
