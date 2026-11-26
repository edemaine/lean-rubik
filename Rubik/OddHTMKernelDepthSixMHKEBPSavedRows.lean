module

public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow14604
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow4931
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow24636
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow803
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow1781
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow971
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow9954

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthSixMHKEBPCheckedCorners : List (Fin 40320) := [3173, 14604, 4931, 24636, 803, 1781, 971, 9954]

theorem depthSixMHKEBP_savedRows_sound (corner : Fin 40320) (member : corner ∈ depthSixMHKEBPCheckedCorners) :
    CosetRowSound depthSixMHKEBPPosition 20 corner physicalBits := by
  simp only [depthSixMHKEBPCheckedCorners, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact depthSixMHKEBP_row3173
  · exact depthSixMHKEBP_row14604
  · exact depthSixMHKEBP_row4931
  · exact depthSixMHKEBP_row24636
  · exact depthSixMHKEBP_row803
  · exact depthSixMHKEBP_row1781
  · exact depthSixMHKEBP_row971
  · exact depthSixMHKEBP_row9954

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
