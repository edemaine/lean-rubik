module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch42
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch43
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup203 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart366 ++
  depthFiveMBKBMRepairPart367 ++
  depthFiveMBKBMRepairPart368

theorem depthFiveMBKBMRepairGroup203_checked :
    depthFiveMBKBMRepairGroup203.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup203, List.all_append, depthFiveMBKBMRepairPart366_checked, depthFiveMBKBMRepairPart367_checked, depthFiveMBKBMRepairPart368_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
