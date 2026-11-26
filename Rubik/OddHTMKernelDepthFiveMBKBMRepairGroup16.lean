module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairPart21
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairPart22
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup16 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart21 ++
  depthFiveMBKBMRepairPart22

theorem depthFiveMBKBMRepairGroup16_checked :
    depthFiveMBKBMRepairGroup16.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup16, List.all_append, depthFiveMBKBMRepairPart21_checked, depthFiveMBKBMRepairPart22_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
