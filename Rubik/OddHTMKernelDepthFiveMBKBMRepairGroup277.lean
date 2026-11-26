module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch58
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup277 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart490 ++
  depthFiveMBKBMRepairPart491 ++
  depthFiveMBKBMRepairPart492

theorem depthFiveMBKBMRepairGroup277_checked :
    depthFiveMBKBMRepairGroup277.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup277, List.all_append, depthFiveMBKBMRepairPart490_checked, depthFiveMBKBMRepairPart491_checked, depthFiveMBKBMRepairPart492_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
