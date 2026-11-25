module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords9_0 : List CosetSolutionWord := [
  ⟨(2663, 33116, 0), 8, 0x4408d2220b⟩,
  ⟨(3489, 9116, 0), 8, 0x4b490225a6⟩,
  ⟨(4304, 30781, 0), 9, 0x84b4d033570⟩,
  ⟨(4304, 30781, 1), 9, 0x709d3033570⟩,
  ⟨(4304, 30781, 3), 9, 0x70988b81d30⟩,
  ⟨(4304, 30781, 4), 9, 0x70ada7484d0⟩,
  ⟨(4304, 30781, 5), 8, 0x5117033570⟩,
  ⟨(4304, 30781, 6), 8, 0x384c4304d0⟩,
  ⟨(4304, 30781, 7), 9, 0x709d30584d0⟩,
  ⟨(4304, 30781, 8), 9, 0x70a1415b570⟩,
  ⟨(4304, 30781, 9), 8, 0x51170584d0⟩,
  ⟨(4304, 30781, 10), 9, 0x70ada853570⟩,
  ⟨(4304, 30781, 11), 8, 0x510c15b570⟩,
  ⟨(4325, 37002, 1), 9, 0xa21d7049121⟩,
  ⟨(5148, 11784, 0), 8, 0x4b490225ab⟩,
  ⟨(7565, 21701, 9), 9, 0xa09a085056d⟩,
  ⟨(7751, 19480, 6), 9, 0x709d6d48524⟩,
  ⟨(8076, 9095, 0), 9, 0x65c0cd3416d⟩,
  ⟨(8076, 9095, 1), 8, 0x510c1310cd⟩,
  ⟨(8076, 9095, 2), 9, 0xa22e07490cd⟩,
  ⟨(8076, 9095, 3), 9, 0x65c161310cd⟩,
  ⟨(8076, 9095, 5), 9, 0x7098860a14d⟩,
  ⟨(8076, 9095, 6), 9, 0xa21d2d3416d⟩,
  ⟨(8076, 9095, 7), 8, 0x3856d590cd⟩,
  ⟨(8076, 9095, 8), 9, 0xa221445c16d⟩,
  ⟨(8076, 9095, 9), 9, 0xa21d2d590cd⟩,
  ⟨(8076, 9095, 10), 8, 0x3856d3416d⟩,
  ⟨(8076, 9095, 11), 8, 0x384c45c16d⟩
]

private theorem aPrefixWords9_0_checked : aPrefixWords9_0.all (CosetSolutionWord.check [] 9) = true := by
  decide +kernel

theorem aPrefixWords9_0_sound (c : Fin 40320) :
    RowSound 9 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords9_0 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords9_0_checked c

def aPrefixWords9_1 : List CosetSolutionWord := [
  ⟨(8868, 21105, 0), 9, 0x84c12d4c10d⟩,
  ⟨(8868, 21105, 2), 9, 0x7222065112d⟩,
  ⟨(8868, 21105, 3), 9, 0x7224286994d⟩,
  ⟨(8868, 21105, 5), 9, 0x7222075c10d⟩,
  ⟨(8868, 21105, 6), 9, 0x72194d4c10d⟩,
  ⟨(8868, 21105, 8), 9, 0x721d644410d⟩,
  ⟨(8868, 21105, 9), 9, 0x72194d4112d⟩,
  ⟨(9413, 23865, 1), 8, 0x48604825ab⟩,
  ⟨(9413, 23865, 10), 8, 0x4408d22426⟩,
  ⟨(10023, 7286, 2), 9, 0x9804c4305b0⟩,
  ⟨(12772, 35624, 4), 8, 0x805ab690e1⟩,
  ⟨(14834, 25748, 7), 9, 0x721d6444121⟩,
  ⟨(14834, 25748, 10), 9, 0xa0995040501⟩,
  ⟨(14967, 28535, 0), 9, 0xa221445c170⟩,
  ⟨(14967, 28535, 1), 8, 0x3856d34170⟩,
  ⟨(14967, 28535, 5), 9, 0xa21d2d34170⟩,
  ⟨(14967, 28535, 6), 9, 0x7098860a150⟩,
  ⟨(14967, 28535, 10), 8, 0x510c1310d0⟩,
  ⟨(14967, 28535, 11), 9, 0x65c161310d0⟩,
  ⟨(15917, 14555, 0), 9, 0x70988609d24⟩,
  ⟨(15917, 14555, 9), 9, 0x70a1415b4c4⟩,
  ⟨(17542, 8367, 0), 9, 0xa09d6149104⟩,
  ⟨(17542, 8367, 6), 9, 0x72220651104⟩,
  ⟨(17542, 8367, 9), 9, 0xa09d6143524⟩,
  ⟨(18463, 25663, 10), 9, 0x18202659124⟩,
  ⟨(20255, 34508, 5), 9, 0x60c09042a08⟩,
  ⟨(20284, 18168, 0), 8, 0x4408d22206⟩,
  ⟨(21179, 19713, 0), 9, 0x721d6444110⟩,
  ⟨(21179, 19713, 5), 9, 0x72194d4c110⟩,
  ⟨(21179, 19713, 6), 9, 0x7222075c110⟩,
  ⟨(21179, 19713, 11), 9, 0x72242869950⟩
]

private theorem aPrefixWords9_1_checked : aPrefixWords9_1.all (CosetSolutionWord.check [] 9) = true := by
  decide +kernel

theorem aPrefixWords9_1_sound (c : Fin 40320) :
    RowSound 9 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords9_1 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords9_1_checked c

def aPrefixWords9_2 : List CosetSolutionWord := [
  ⟨(21979, 3421, 1), 9, 0x70ada85356d⟩,
  ⟨(21979, 3421, 6), 8, 0x511703356d⟩,
  ⟨(21979, 3421, 10), 9, 0x709d303356d⟩,
  ⟨(22732, 34391, 7), 9, 0xa225a759110⟩,
  ⟨(24695, 3328, 6), 9, 0xa0a14d304c4⟩,
  ⟨(26988, 4952, 9), 8, 0x68609810e1⟩,
  ⟨(28117, 12845, 0), 9, 0x65b5304b510⟩,
  ⟨(28117, 12845, 1), 9, 0xa099504b510⟩,
  ⟨(28117, 12845, 3), 9, 0x65b50448530⟩,
  ⟨(28117, 12845, 4), 9, 0xa0a1a650530⟩,
  ⟨(28117, 12845, 7), 9, 0xa0995040530⟩,
  ⟨(28117, 12845, 8), 9, 0xa09d6143510⟩,
  ⟨(28117, 12845, 10), 9, 0x721d6448530⟩,
  ⟨(28425, 36256, 0), 8, 0x384c430564⟩,
  ⟨(28425, 36256, 1), 8, 0x5117058564⟩,
  ⟨(28425, 36256, 2), 8, 0x384c45c0c4⟩,
  ⟨(28425, 36256, 6), 9, 0x70ada748564⟩,
  ⟨(28425, 36256, 7), 9, 0xa2182b6a144⟩,
  ⟨(28425, 36256, 8), 8, 0x3856d340c4⟩,
  ⟨(28953, 16000, 10), 8, 0x405a46a20b⟩,
  ⟨(29114, 19484, 1), 9, 0x709d6d48521⟩,
  ⟨(30253, 14562, 0), 8, 0x510c131161⟩,
  ⟨(30253, 14562, 1), 9, 0xa22e0749161⟩,
  ⟨(30253, 14562, 4), 8, 0x510c15b4c1⟩,
  ⟨(30253, 14562, 6), 8, 0x3856d59161⟩,
  ⟨(30253, 14562, 8), 8, 0x51170334c1⟩,
  ⟨(30512, 30911, 1), 8, 0x4b4902202b⟩,
  ⟨(30512, 30911, 10), 8, 0x405a46a206⟩,
  ⟨(30512, 30911, 11), 9, 0x9692043ae06⟩
]

private theorem aPrefixWords9_2_checked : aPrefixWords9_2.all (CosetSolutionWord.check [] 9) = true := by
  decide +kernel

theorem aPrefixWords9_2_sound (c : Fin 40320) :
    RowSound 9 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords9_2 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords9_2_checked c

def aPrefixWords9_3 : List CosetSolutionWord := [
  ⟨(33825, 25744, 3), 9, 0x721d6448504⟩,
  ⟨(33825, 25744, 4), 9, 0x721d6444124⟩,
  ⟨(33825, 25744, 5), 9, 0xa0995040504⟩,
  ⟨(33825, 25744, 6), 9, 0xa0a1a650504⟩,
  ⟨(33825, 25744, 7), 9, 0x72242869d64⟩,
  ⟨(33825, 25744, 9), 9, 0x84c12d4c124⟩,
  ⟨(33825, 25744, 11), 9, 0x65b53040504⟩,
  ⟨(34855, 11138, 10), 9, 0x10440f009d30⟩,
  ⟨(34855, 12164, 2), 7, 0x34c13b56d⟩,
  ⟨(34855, 29252, 7), 7, 0x4161540d0⟩,
  ⟨(35494, 4045, 9), 9, 0x70a6075850d⟩,
  ⟨(37214, 36749, 1), 9, 0x721d644852d⟩,
  ⟨(37214, 36749, 10), 9, 0xa099504b50d⟩,
  ⟨(37803, 18218, 4), 9, 0x8241615b424⟩,
  ⟨(38106, 36260, 6), 8, 0x5117058561⟩,
  ⟨(38106, 36260, 7), 9, 0xa221445c0c1⟩,
  ⟨(38106, 36260, 10), 9, 0x709d3058561⟩,
  ⟨(38106, 36260, 11), 8, 0x3856d340c1⟩,
  ⟨(40156, 5895, 7), 9, 0x822a044c088⟩,
  ⟨(40156, 17985, 7), 9, 0x7219a851170⟩
]

private theorem aPrefixWords9_3_checked : aPrefixWords9_3.all (CosetSolutionWord.check [] 9) = true := by
  decide +kernel

theorem aPrefixWords9_3_sound (c : Fin 40320) :
    RowSound 9 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords9_3 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords9_3_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
