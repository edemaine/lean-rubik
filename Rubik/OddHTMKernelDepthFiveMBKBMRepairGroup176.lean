module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch35
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch36
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup176 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart311 ++
  depthFiveMBKBMRepairPart312 ++
  depthFiveMBKBMRepairPart313 ++
  depthFiveMBKBMRepairPart314 ++
  depthFiveMBKBMRepairPart315

theorem depthFiveMBKBMRepairGroup176_checked :
    depthFiveMBKBMRepairGroup176.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup176, List.all_append, depthFiveMBKBMRepairPart311_checked, depthFiveMBKBMRepairPart312_checked, depthFiveMBKBMRepairPart313_checked, depthFiveMBKBMRepairPart314_checked, depthFiveMBKBMRepairPart315_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
