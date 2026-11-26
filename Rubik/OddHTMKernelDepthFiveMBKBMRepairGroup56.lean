module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch9
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch10
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup56 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart103 ++
  depthFiveMBKBMRepairPart104

theorem depthFiveMBKBMRepairGroup56_checked :
    depthFiveMBKBMRepairGroup56.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup56, List.all_append, depthFiveMBKBMRepairPart103_checked, depthFiveMBKBMRepairPart104_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
