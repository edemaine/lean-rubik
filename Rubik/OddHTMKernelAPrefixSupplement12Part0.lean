module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords12_0 : List CosetSolutionWord := [
  ⟨(7506, 39186, 0), 12, 0x3050d0a1ab0a1a7⟩,
  ⟨(7506, 39186, 5), 12, 0x3050d0a48b6a60a⟩,
  ⟨(7506, 39186, 11), 12, 0x305246a0862220a⟩,
  ⟨(9227, 142, 2), 12, 0x4856d0ada809827⟩,
  ⟨(9227, 142, 3), 12, 0x4416182c2882c8a⟩,
  ⟨(9227, 142, 6), 12, 0x440cd0ada809827⟩,
  ⟨(9227, 142, 7), 12, 0x484c469a0982c8a⟩,
  ⟨(9227, 142, 8), 12, 0x440cd0ada96ac27⟩,
  ⟨(9227, 142, 9), 12, 0x440cd098886ac27⟩,
  ⟨(9227, 142, 10), 12, 0x44161819a96ac27⟩,
  ⟨(9227, 142, 11), 12, 0x440cd098892188a⟩,
  ⟨(18037, 5053, 7), 12, 0x484c469a0982c87⟩,
  ⟨(18037, 5053, 8), 12, 0x440cd0ada96ac2a⟩,
  ⟨(19517, 27947, 2), 12, 0x405648188982e07⟩,
  ⟨(19517, 27947, 7), 12, 0x404d009a0882e07⟩,
  ⟨(22019, 5048, 2), 12, 0x405648188822c87⟩,
  ⟨(22019, 5048, 8), 12, 0x404d00ac898182a⟩,
  ⟨(25496, 34959, 2), 12, 0x4856d0988922daa⟩,
  ⟨(25496, 34959, 7), 12, 0x4416182c290ae07⟩
]

private theorem aPrefixWords12_0_checked : aPrefixWords12_0.all (CosetSolutionWord.check [] 12) = true := by
  decide +kernel

theorem aPrefixWords12_0_sound (c : Fin 40320) :
    RowSound 12 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords12_0 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords12_0_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
