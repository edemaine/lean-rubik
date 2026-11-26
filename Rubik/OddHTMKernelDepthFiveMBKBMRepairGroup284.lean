module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch59
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch60
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup284 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart500 ++
  depthFiveMBKBMRepairPart501 ++
  depthFiveMBKBMRepairPart502 ++
  depthFiveMBKBMRepairPart503 ++
  depthFiveMBKBMRepairPart504 ++
  depthFiveMBKBMRepairPart505 ++
  depthFiveMBKBMRepairPart506 ++
  depthFiveMBKBMRepairPart507 ++
  depthFiveMBKBMRepairPart508

theorem depthFiveMBKBMRepairGroup284_checked :
    depthFiveMBKBMRepairGroup284.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup284, List.all_append, depthFiveMBKBMRepairPart500_checked, depthFiveMBKBMRepairPart501_checked, depthFiveMBKBMRepairPart502_checked, depthFiveMBKBMRepairPart503_checked, depthFiveMBKBMRepairPart504_checked, depthFiveMBKBMRepairPart505_checked, depthFiveMBKBMRepairPart506_checked, depthFiveMBKBMRepairPart507_checked, depthFiveMBKBMRepairPart508_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
