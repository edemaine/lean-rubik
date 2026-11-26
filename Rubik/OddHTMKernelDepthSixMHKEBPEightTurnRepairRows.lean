module

public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnRepairPart0
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnRepairPart1
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnRepairPart2
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnRepairPart3
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnRepairPart4
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnRepairPart5
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnRepairPart6
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnRepairPart7
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnRepairPart8
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnRepairPart9
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnRepairPart10

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def mhkebpEightTurnRepairCorners : List (Fin 40320) :=
  mhkebpEightTurnRepairCorners0 ++
  mhkebpEightTurnRepairCorners1 ++
  mhkebpEightTurnRepairCorners2 ++
  mhkebpEightTurnRepairCorners3 ++
  mhkebpEightTurnRepairCorners4 ++
  mhkebpEightTurnRepairCorners5 ++
  mhkebpEightTurnRepairCorners6 ++
  mhkebpEightTurnRepairCorners7 ++
  mhkebpEightTurnRepairCorners8 ++
  mhkebpEightTurnRepairCorners9 ++
  mhkebpEightTurnRepairCorners10

theorem mhkebpEightTurnRepairCorners_card : mhkebpEightTurnRepairCorners.toFinset.card = 77 := by
  decide +kernel

theorem mhkebpEightTurnRepairCorners_sound (corner : Fin 40320)
    (member : corner ∈ mhkebpEightTurnRepairCorners) :
    CosetRowSound depthSixMHKEBPPosition 20 corner physicalBits := by
  unfold mhkebpEightTurnRepairCorners at member
  rcases List.mem_append.mp member with earlier10 | included
  swap
  · exact mhkebpEightTurnRepairCorners10_sound corner included
  rcases List.mem_append.mp earlier10 with earlier9 | included
  swap
  · exact mhkebpEightTurnRepairCorners9_sound corner included
  rcases List.mem_append.mp earlier9 with earlier8 | included
  swap
  · exact mhkebpEightTurnRepairCorners8_sound corner included
  rcases List.mem_append.mp earlier8 with earlier7 | included
  swap
  · exact mhkebpEightTurnRepairCorners7_sound corner included
  rcases List.mem_append.mp earlier7 with earlier6 | included
  swap
  · exact mhkebpEightTurnRepairCorners6_sound corner included
  rcases List.mem_append.mp earlier6 with earlier5 | included
  swap
  · exact mhkebpEightTurnRepairCorners5_sound corner included
  rcases List.mem_append.mp earlier5 with earlier4 | included
  swap
  · exact mhkebpEightTurnRepairCorners4_sound corner included
  rcases List.mem_append.mp earlier4 with earlier3 | included
  swap
  · exact mhkebpEightTurnRepairCorners3_sound corner included
  rcases List.mem_append.mp earlier3 with earlier2 | included
  swap
  · exact mhkebpEightTurnRepairCorners2_sound corner included
  rcases List.mem_append.mp earlier2 with earlier1 | included
  swap
  · exact mhkebpEightTurnRepairCorners1_sound corner included
  exact mhkebpEightTurnRepairCorners0_sound corner earlier1

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
