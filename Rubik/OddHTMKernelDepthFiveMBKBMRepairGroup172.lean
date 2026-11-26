module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch35
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup172 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart305 ++
  depthFiveMBKBMRepairPart306

theorem depthFiveMBKBMRepairGroup172_checked :
    depthFiveMBKBMRepairGroup172.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup172, List.all_append, depthFiveMBKBMRepairPart305_checked, depthFiveMBKBMRepairPart306_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
