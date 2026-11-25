module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords11_108 : List CosetSolutionWord := [
  ⟨(34193, 4489, 6), 11, 0x182a684c12352d⟩,
  ⟨(34193, 4489, 8), 11, 0x18278116d8110d⟩,
  ⟨(34193, 4489, 10), 11, 0x2e07235612352d⟩,
  ⟨(34193, 18826, 0), 10, 0xca0b6066ae01⟩,
  ⟨(34193, 18826, 1), 9, 0x98048609a01⟩,
  ⟨(34193, 18826, 2), 10, 0x1046c0e909a01⟩,
  ⟨(34193, 18826, 3), 10, 0x1046c10a6ae01⟩,
  ⟨(34193, 18826, 4), 10, 0xca0b60b09a01⟩,
  ⟨(34193, 18826, 5), 11, 0x1d6d090c442a01⟩,
  ⟨(34193, 18826, 6), 11, 0x1d6d0910a09a01⟩,
  ⟨(34193, 18826, 7), 11, 0x20864848609a01⟩,
  ⟨(34193, 18826, 8), 10, 0x1046c0d03a601⟩,
  ⟨(34193, 18826, 9), 10, 0x130090e96ae01⟩,
  ⟨(34259, 3524, 1), 11, 0x29b0219a66ae07⟩,
  ⟨(34259, 36896, 2), 11, 0x4880c14d09a0b⟩,
  ⟨(34259, 36896, 8), 11, 0x489684e181886⟩,
  ⟨(34259, 36896, 11), 11, 0x4880c14d0ac86⟩,
  ⟨(34320, 4414, 3), 11, 0x4030440c45342b⟩,
  ⟨(34320, 4414, 4), 11, 0x4030485645342b⟩,
  ⟨(34320, 4414, 7), 11, 0x4030484d038606⟩,
  ⟨(34348, 14189, 3), 11, 0x40ed4056433601⟩,
  ⟨(34348, 14189, 8), 11, 0x40ed4b5705b601⟩,
  ⟨(34403, 34117, 3), 11, 0x1e080a1a1810c4⟩
]

private theorem aPrefixWords11_108_checked : aPrefixWords11_108.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_108_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_108 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_108_checked c

def aPrefixWords11_109 : List CosetSolutionWord := [
  ⟨(34598, 14666, 7), 11, 0x5646a1246a1a9⟩,
  ⟨(34598, 14666, 11), 10, 0x2b0c0ed0a088⟩,
  ⟨(34598, 14684, 1), 11, 0x4088090ed09888⟩,
  ⟨(34598, 14684, 7), 11, 0x40896c141819a9⟩,
  ⟨(34598, 14684, 8), 11, 0x4088090ed0ada9⟩,
  ⟨(34598, 14684, 9), 11, 0x408b0b4ed821a9⟩,
  ⟨(34598, 36499, 2), 11, 0x1e014c0c458607⟩,
  ⟨(34598, 36499, 3), 11, 0x1e014c16d30607⟩,
  ⟨(34598, 36499, 4), 11, 0x29a44b4c1591aa⟩,
  ⟨(34598, 36499, 6), 11, 0x1e01410cd30607⟩,
  ⟨(34598, 36499, 8), 11, 0x1e0141161591aa⟩,
  ⟨(34630, 8635, 0), 11, 0x2a080a489805b0⟩,
  ⟨(34630, 8635, 1), 11, 0x28300a5a82242d⟩,
  ⟨(34630, 8635, 3), 11, 0x28300a0292242d⟩,
  ⟨(34630, 8635, 4), 11, 0x1da822208805b0⟩,
  ⟨(34630, 8635, 5), 11, 0x2a096a089805b0⟩,
  ⟨(34630, 8635, 8), 11, 0x28300a5a98202d⟩,
  ⟨(34630, 19818, 0), 11, 0x2a012242822201⟩,
  ⟨(34630, 19818, 1), 11, 0x25a431201534c4⟩,
  ⟨(34630, 19818, 4), 11, 0x1da1224896a601⟩,
  ⟨(34630, 19818, 8), 11, 0x1c2d0a0292242d⟩,
  ⟨(34630, 19818, 10), 11, 0x1c2d0a5a82242d⟩,
  ⟨(34635, 12987, 3), 11, 0x40e1491705c0ed⟩,
  ⟨(34666, 10036, 7), 11, 0x40870a0888220a⟩,
  ⟨(34666, 10036, 8), 11, 0x40870a0890a5a7⟩,
  ⟨(34666, 10036, 11), 11, 0x40870a6096a1a7⟩,
  ⟨(34666, 18126, 8), 11, 0x28280ae045c08d⟩,
  ⟨(34666, 18126, 9), 11, 0x1c882188d3408d⟩,
  ⟨(34666, 18126, 11), 11, 0x1c8982c8d3408d⟩,
  ⟨(34666, 25502, 0), 11, 0x11616982622e08⟩
]

private theorem aPrefixWords11_109_checked : aPrefixWords11_109.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_109_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_109 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_109_checked c

def aPrefixWords11_110 : List CosetSolutionWord := [
  ⟨(34722, 19035, 6), 11, 0x2a066ac90240d0⟩,
  ⟨(34722, 19035, 8), 11, 0x2a0669a0180570⟩,
  ⟨(34722, 19035, 9), 11, 0x1dab22e0180570⟩,
  ⟨(34803, 36599, 8), 11, 0x28862220669144⟩,
  ⟨(34803, 36599, 11), 11, 0x1c260a1a6804e4⟩,
  ⟨(34808, 27110, 2), 11, 0x48782c2b6ada4⟩,
  ⟨(34808, 27110, 5), 11, 0x48a69a0b099a4⟩,
  ⟨(34808, 27110, 8), 11, 0x48a69a066ada4⟩,
  ⟨(34808, 27110, 11), 11, 0x48a6ac86099a4⟩,
  ⟨(34808, 28315, 0), 11, 0x29a60ac8b685b0⟩,
  ⟨(34808, 28315, 3), 11, 0x282d0982b22c30⟩,
  ⟨(34808, 28315, 6), 11, 0x29ab8188b685b0⟩,
  ⟨(34808, 28315, 8), 11, 0x282d0ae0b69830⟩,
  ⟨(34808, 28315, 9), 11, 0x1e06219a6685b0⟩,
  ⟨(34808, 36066, 0), 11, 0x29a122c26219a1⟩,
  ⟨(34808, 36066, 3), 11, 0x1c300ae0b69830⟩,
  ⟨(34808, 36066, 4), 11, 0x18304408d39124⟩,
  ⟨(34808, 36066, 6), 11, 0x29a1219ab219a1⟩,
  ⟨(34808, 36066, 8), 11, 0x1830486043c104⟩,
  ⟨(34808, 36066, 9), 11, 0x1e0122c8b82da1⟩,
  ⟨(34822, 18971, 7), 11, 0x34ed490c130490⟩,
  ⟨(34822, 18971, 9), 11, 0x3550440cd58490⟩,
  ⟨(34822, 18971, 11), 11, 0x35504856d58490⟩,
  ⟨(34914, 37214, 8), 10, 0x90590d0225aa⟩,
  ⟨(34930, 36866, 2), 11, 0x5248196481a0b⟩,
  ⟨(34970, 31467, 4), 11, 0x1e09225a16852d⟩,
  ⟨(34970, 31467, 8), 11, 0x29a8821a16852d⟩,
  ⟨(35010, 40313, 1), 11, 0x29b00ada621827⟩,
  ⟨(35010, 40313, 6), 11, 0x1db022e060988a⟩,
  ⟨(35010, 40313, 8), 11, 0x1db02182b0988a⟩,
  ⟨(35010, 40313, 11), 11, 0x1db022e0b82c27⟩,
  ⟨(35054, 26046, 4), 11, 0x1c862209043490⟩
]

private theorem aPrefixWords11_110_checked : aPrefixWords11_110.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_110_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_110 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_110_checked c

def aPrefixWords11_111 : List CosetSolutionWord := [
  ⟨(35186, 9593, 5), 11, 0x1db0225a80a08a⟩,
  ⟨(35186, 9593, 8), 11, 0x1db0220290a08a⟩,
  ⟨(35186, 9593, 10), 11, 0x29b00a60822027⟩,
  ⟨(35186, 9593, 11), 11, 0x1db0225a96a427⟩,
  ⟨(35290, 7795, 1), 11, 0x402821830510c4⟩,
  ⟨(35330, 34191, 1), 11, 0x1c268116d82826⟩,
  ⟨(35330, 34191, 6), 11, 0x1c26811213b608⟩,
  ⟨(35332, 30001, 6), 11, 0x116d0a0272360b⟩,
  ⟨(35332, 30001, 7), 11, 0x10c46a48a2360b⟩,
  ⟨(35332, 30001, 9), 11, 0x10c46a02481e06⟩,
  ⟨(35332, 30001, 10), 11, 0x116d0a42481e06⟩,
  ⟨(35346, 6908, 1), 11, 0x28866852d81164⟩,
  ⟨(35346, 6908, 3), 11, 0x288b0c121234c4⟩,
  ⟨(35353, 4179, 0), 11, 0x402722c8609a07⟩,
  ⟨(35353, 4179, 3), 11, 0x402721a066ae07⟩,
  ⟨(35353, 4179, 9), 11, 0x402722c8b82daa⟩,
  ⟨(35353, 11599, 1), 11, 0x354d5402b6a486⟩,
  ⟨(35353, 11599, 2), 11, 0x34f03c02622086⟩,
  ⟨(35353, 11599, 3), 11, 0x34f03c0262260b⟩,
  ⟨(35353, 11599, 4), 11, 0x34f05348b8220b⟩,
  ⟨(35353, 11599, 6), 11, 0x34f03c02b6a486⟩,
  ⟨(35353, 11599, 7), 11, 0x354d5402622086⟩,
  ⟨(35353, 11599, 9), 11, 0x354d3b48b8220b⟩,
  ⟨(35353, 11599, 11), 11, 0x354d540262260b⟩,
  ⟨(35353, 13919, 4), 11, 0x402709886699a7⟩,
  ⟨(35353, 13919, 8), 11, 0x40270adab81a0a⟩,
  ⟨(35353, 13919, 11), 11, 0x40270988b0ae0a⟩
]

private theorem aPrefixWords11_111_checked : aPrefixWords11_111.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_111_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_111 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_111_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
