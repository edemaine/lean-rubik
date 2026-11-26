module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch54
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch55
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup263 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart462 ++
  depthFiveMBKBMRepairPart463 ++
  depthFiveMBKBMRepairPart464 ++
  depthFiveMBKBMRepairPart465 ++
  depthFiveMBKBMRepairPart466 ++
  depthFiveMBKBMRepairPart467

theorem depthFiveMBKBMRepairGroup263_checked :
    depthFiveMBKBMRepairGroup263.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup263, List.all_append, depthFiveMBKBMRepairPart462_checked, depthFiveMBKBMRepairPart463_checked, depthFiveMBKBMRepairPart464_checked, depthFiveMBKBMRepairPart465_checked, depthFiveMBKBMRepairPart466_checked, depthFiveMBKBMRepairPart467_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
