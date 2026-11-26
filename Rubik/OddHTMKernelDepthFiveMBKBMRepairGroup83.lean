module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch15
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup83 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart145 ++
  depthFiveMBKBMRepairPart146

theorem depthFiveMBKBMRepairGroup83_checked :
    depthFiveMBKBMRepairGroup83.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup83, List.all_append, depthFiveMBKBMRepairPart145_checked, depthFiveMBKBMRepairPart146_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
