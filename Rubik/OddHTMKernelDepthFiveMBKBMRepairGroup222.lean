module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch46
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup222 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart398 ++
  depthFiveMBKBMRepairPart399

theorem depthFiveMBKBMRepairGroup222_checked :
    depthFiveMBKBMRepairGroup222.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup222, List.all_append, depthFiveMBKBMRepairPart398_checked, depthFiveMBKBMRepairPart399_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
