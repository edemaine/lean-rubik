module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch40
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup195 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart350 ++
  depthFiveMBKBMRepairPart351

theorem depthFiveMBKBMRepairGroup195_checked :
    depthFiveMBKBMRepairGroup195.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup195, List.all_append, depthFiveMBKBMRepairPart350_checked, depthFiveMBKBMRepairPart351_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
