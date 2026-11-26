module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch75
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch76
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup350 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart627 ++
  depthFiveMBKBMRepairPart628 ++
  depthFiveMBKBMRepairPart629 ++
  depthFiveMBKBMRepairPart630 ++
  depthFiveMBKBMRepairPart631 ++
  depthFiveMBKBMRepairPart632

theorem depthFiveMBKBMRepairGroup350_checked :
    depthFiveMBKBMRepairGroup350.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup350, List.all_append, depthFiveMBKBMRepairPart627_checked, depthFiveMBKBMRepairPart628_checked, depthFiveMBKBMRepairPart629_checked, depthFiveMBKBMRepairPart630_checked, depthFiveMBKBMRepairPart631_checked, depthFiveMBKBMRepairPart632_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
