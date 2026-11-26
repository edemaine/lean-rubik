module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch63
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch64
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup298 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart533 ++
  depthFiveMBKBMRepairPart534 ++
  depthFiveMBKBMRepairPart535 ++
  depthFiveMBKBMRepairPart536

theorem depthFiveMBKBMRepairGroup298_checked :
    depthFiveMBKBMRepairGroup298.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup298, List.all_append, depthFiveMBKBMRepairPart533_checked, depthFiveMBKBMRepairPart534_checked, depthFiveMBKBMRepairPart535_checked, depthFiveMBKBMRepairPart536_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
