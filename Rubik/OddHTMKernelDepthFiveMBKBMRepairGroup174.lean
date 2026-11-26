module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch35
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup174 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart308 ++
  depthFiveMBKBMRepairPart309

theorem depthFiveMBKBMRepairGroup174_checked :
    depthFiveMBKBMRepairGroup174.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup174, List.all_append, depthFiveMBKBMRepairPart308_checked, depthFiveMBKBMRepairPart309_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
