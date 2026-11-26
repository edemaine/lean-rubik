module

public import Rubik.OddHTMKernelDepthSixMHKEBPMoreSavedRows
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCoveredRows
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnColumnOnlyRows

/-! Combine independently checked MHKEBP rows in one cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

def depthSixMHKEBPVerifiedCorners : List (Fin 40320) :=
  depthSixMHKEBPAllCheckedCorners ++
    mhkebpEightTurnCoveredCorners ++ mhkebpEightTurnColumnOnlyCorners

theorem depthSixMHKEBPVerifiedCorners_card :
    depthSixMHKEBPVerifiedCorners.toFinset.card = 140 := by
  decide +kernel

theorem depthSixMHKEBPVerifiedCorners_sound (corner : Fin 40320)
    (member : corner ∈ depthSixMHKEBPVerifiedCorners) :
    CosetRowSound depthSixMHKEBPPosition 20 corner physicalBits := by
  unfold depthSixMHKEBPVerifiedCorners at member
  rcases List.mem_append.mp member with previous | columns
  · rcases List.mem_append.mp previous with saved | eight
    · exact depthSixMHKEBP_allCheckedRows_sound corner saved
    · exact mhkebpEightTurnCoveredCorners_sound corner eight
  · exact mhkebpEightTurnColumnOnlyCorners_sound corner columns

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
