module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch44
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup210 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart382 ++
  depthFiveMBKBMRepairPart383

theorem depthFiveMBKBMRepairGroup210_checked :
    depthFiveMBKBMRepairGroup210.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup210, List.all_append, depthFiveMBKBMRepairPart382_checked, depthFiveMBKBMRepairPart383_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
