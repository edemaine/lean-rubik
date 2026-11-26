module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch47
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup226 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart403 ++
  depthFiveMBKBMRepairPart404

theorem depthFiveMBKBMRepairGroup226_checked :
    depthFiveMBKBMRepairGroup226.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup226, List.all_append, depthFiveMBKBMRepairPart403_checked, depthFiveMBKBMRepairPart404_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
