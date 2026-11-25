module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords10_4 : List CosetSolutionWord := [
  ⟨(33256, 8866, 10), 10, 0x20a6ae09221a7⟩,
  ⟨(33305, 31653, 6), 10, 0x2088209049144⟩,
  ⟨(33305, 31653, 10), 10, 0x2090a20141144⟩,
  ⟨(33305, 31653, 11), 10, 0x2090a42d484e4⟩,
  ⟨(33405, 4190, 4), 10, 0xd00911032a01⟩,
  ⟨(34138, 23482, 8), 10, 0x16182c28805a8⟩,
  ⟨(34257, 13776, 4), 10, 0x20b81a0159141⟩,
  ⟨(34257, 13776, 5), 10, 0x2060ae0159141⟩,
  ⟨(34259, 23685, 9), 10, 0x161821504c02d⟩,
  ⟨(34747, 36302, 8), 10, 0xc16982968609⟩,
  ⟨(35283, 2225, 4), 10, 0x1a66ada15b4f0⟩,
  ⟨(35330, 25350, 6), 10, 0x1a76a08b81827⟩,
  ⟨(35516, 3350, 3), 10, 0x8b0c1502208b⟩,
  ⟨(35516, 3350, 10), 10, 0x86684e46a1a6⟩,
  ⟨(35538, 7775, 9), 10, 0x1b0491703ac90⟩,
  ⟨(35702, 21305, 4), 10, 0x1a88202b69c90⟩,
  ⟨(35702, 21305, 10), 10, 0x1a90a48b82890⟩,
  ⟨(36600, 16643, 3), 10, 0x1216a429685a4⟩,
  ⟨(36628, 24958, 0), 10, 0x144411a653429⟩,
  ⟨(36628, 24958, 1), 10, 0x14432830491a8⟩,
  ⟨(36740, 27864, 2), 10, 0x161819a80b489⟩,
  ⟨(36771, 16413, 5), 10, 0xe15c02624170⟩,
  ⟨(36771, 16413, 8), 10, 0xe15c02b690d0⟩,
  ⟨(37536, 20187, 5), 10, 0x1a13052132a0a⟩,
  ⟨(37683, 2648, 4), 10, 0xcd805704342d⟩,
  ⟨(38224, 21990, 6), 10, 0x20b0ac8969c30⟩,
  ⟨(38419, 17085, 1), 10, 0x1b04c0c432a04⟩,
  ⟨(38426, 3485, 7), 10, 0x10d8052d59204⟩,
  ⟨(38849, 1111, 6), 10, 0x1613a601591b0⟩
]

private theorem aPrefixWords10_4_checked : aPrefixWords10_4.all (CosetSolutionWord.check [] 10) = true := by
  decide +kernel

theorem aPrefixWords10_4_sound (c : Fin 40320) :
    RowSound 10 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords10_4 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords10_4_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
