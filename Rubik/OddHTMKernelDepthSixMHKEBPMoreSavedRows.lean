module

public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRows
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow6698
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow4190
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow3283
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow1095
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow14601
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow4063
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow9912
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow1408
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow2415
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow327
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow23229
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow3381
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow7050
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow1335
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow238
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow2998
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow6690
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow439
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow783
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow2981
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow2069
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow23899
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow24019
public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow1513

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def depthSixMHKEBPAdditionalCorners : List (Fin 40320) := [6698, 4190, 3283, 1095, 14601, 4063, 9912, 1408, 2415, 327, 23229, 3381, 7050, 1335, 238, 2998, 6690, 439, 783, 2981, 2069, 23899, 24019, 1513]

theorem depthSixMHKEBP_additionalRows_sound (corner : Fin 40320)
    (member : corner ∈ depthSixMHKEBPAdditionalCorners) :
    CosetRowSound depthSixMHKEBPPosition 20 corner physicalBits := by
  simp only [depthSixMHKEBPAdditionalCorners, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact depthSixMHKEBP_row6698
  · exact depthSixMHKEBP_row4190
  · exact depthSixMHKEBP_row3283
  · exact depthSixMHKEBP_row1095
  · exact depthSixMHKEBP_row14601
  · exact depthSixMHKEBP_row4063
  · exact depthSixMHKEBP_row9912
  · exact depthSixMHKEBP_row1408
  · exact depthSixMHKEBP_row2415
  · exact depthSixMHKEBP_row327
  · exact depthSixMHKEBP_row23229
  · exact depthSixMHKEBP_row3381
  · exact depthSixMHKEBP_row7050
  · exact depthSixMHKEBP_row1335
  · exact depthSixMHKEBP_row238
  · exact depthSixMHKEBP_row2998
  · exact depthSixMHKEBP_row6690
  · exact depthSixMHKEBP_row439
  · exact depthSixMHKEBP_row783
  · exact depthSixMHKEBP_row2981
  · exact depthSixMHKEBP_row2069
  · exact depthSixMHKEBP_row23899
  · exact depthSixMHKEBP_row24019
  · exact depthSixMHKEBP_row1513

def depthSixMHKEBPAllCheckedCorners : List (Fin 40320) :=
  depthSixMHKEBPCheckedCorners ++ depthSixMHKEBPAdditionalCorners

theorem depthSixMHKEBP_allCheckedRows_sound (corner : Fin 40320)
    (member : corner ∈ depthSixMHKEBPAllCheckedCorners) :
    CosetRowSound depthSixMHKEBPPosition 20 corner physicalBits := by
  rcases List.mem_append.mp member with old | added
  · exact depthSixMHKEBP_savedRows_sound corner old
  · exact depthSixMHKEBP_additionalRows_sound corner added

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
