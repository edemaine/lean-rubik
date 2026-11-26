module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch48
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup232 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart412 ++
  depthFiveMBKBMRepairPart413

theorem depthFiveMBKBMRepairGroup232_checked :
    depthFiveMBKBMRepairGroup232.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup232, List.all_append, depthFiveMBKBMRepairPart412_checked, depthFiveMBKBMRepairPart413_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
