module

public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnColumnOnlyPart0
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnColumnOnlyPart1
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnColumnOnlyPart2
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnColumnOnlyPart3

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def mhkebpEightTurnColumnOnlyCorners : List (Fin 40320) :=
  mhkebpEightTurnColumnOnlyCorners0 ++
  mhkebpEightTurnColumnOnlyCorners1 ++
  mhkebpEightTurnColumnOnlyCorners2 ++
  mhkebpEightTurnColumnOnlyCorners3

theorem mhkebpEightTurnColumnOnlyCorners_card : mhkebpEightTurnColumnOnlyCorners.toFinset.card = 20 := by
  decide +kernel

theorem mhkebpEightTurnColumnOnlyCorners_sound (corner : Fin 40320)
    (member : corner ∈ mhkebpEightTurnColumnOnlyCorners) :
    CosetRowSound depthSixMHKEBPPosition 20 corner physicalBits := by
  unfold mhkebpEightTurnColumnOnlyCorners at member
  rcases List.mem_append.mp member with earlier3 | included
  swap
  · exact mhkebpEightTurnColumnOnlyCorners3_sound corner included
  rcases List.mem_append.mp earlier3 with earlier2 | included
  swap
  · exact mhkebpEightTurnColumnOnlyCorners2_sound corner included
  rcases List.mem_append.mp earlier2 with earlier1 | included
  swap
  · exact mhkebpEightTurnColumnOnlyCorners1_sound corner included
  exact mhkebpEightTurnColumnOnlyCorners0_sound corner earlier1

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
