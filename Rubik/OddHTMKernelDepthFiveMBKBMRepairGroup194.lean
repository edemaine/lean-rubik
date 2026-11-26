module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch40
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup194 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart346 ++
  depthFiveMBKBMRepairPart347 ++
  depthFiveMBKBMRepairPart348 ++
  depthFiveMBKBMRepairPart349

theorem depthFiveMBKBMRepairGroup194_checked :
    depthFiveMBKBMRepairGroup194.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup194, List.all_append, depthFiveMBKBMRepairPart346_checked, depthFiveMBKBMRepairPart347_checked, depthFiveMBKBMRepairPart348_checked, depthFiveMBKBMRepairPart349_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
