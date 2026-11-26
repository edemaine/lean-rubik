module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch43
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup206 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart372 ++
  depthFiveMBKBMRepairPart373

theorem depthFiveMBKBMRepairGroup206_checked :
    depthFiveMBKBMRepairGroup206.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup206, List.all_append, depthFiveMBKBMRepairPart372_checked, depthFiveMBKBMRepairPart373_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
