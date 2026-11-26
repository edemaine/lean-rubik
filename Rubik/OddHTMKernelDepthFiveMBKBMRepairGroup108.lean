module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch20
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch21
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup108 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart190 ++
  depthFiveMBKBMRepairPart191 ++
  depthFiveMBKBMRepairPart192 ++
  depthFiveMBKBMRepairPart193 ++
  depthFiveMBKBMRepairPart194

theorem depthFiveMBKBMRepairGroup108_checked :
    depthFiveMBKBMRepairGroup108.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup108, List.all_append, depthFiveMBKBMRepairPart190_checked, depthFiveMBKBMRepairPart191_checked, depthFiveMBKBMRepairPart192_checked, depthFiveMBKBMRepairPart193_checked, depthFiveMBKBMRepairPart194_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
