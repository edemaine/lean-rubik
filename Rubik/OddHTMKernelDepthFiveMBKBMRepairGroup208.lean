module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch43
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch44
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup208 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart375 ++
  depthFiveMBKBMRepairPart376 ++
  depthFiveMBKBMRepairPart377 ++
  depthFiveMBKBMRepairPart378 ++
  depthFiveMBKBMRepairPart379 ++
  depthFiveMBKBMRepairPart380

theorem depthFiveMBKBMRepairGroup208_checked :
    depthFiveMBKBMRepairGroup208.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup208, List.all_append, depthFiveMBKBMRepairPart375_checked, depthFiveMBKBMRepairPart376_checked, depthFiveMBKBMRepairPart377_checked, depthFiveMBKBMRepairPart378_checked, depthFiveMBKBMRepairPart379_checked, depthFiveMBKBMRepairPart380_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
