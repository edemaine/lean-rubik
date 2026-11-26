module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch28
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup144 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart254 ++
  depthFiveMBKBMRepairPart255

theorem depthFiveMBKBMRepairGroup144_checked :
    depthFiveMBKBMRepairGroup144.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup144, List.all_append, depthFiveMBKBMRepairPart254_checked, depthFiveMBKBMRepairPart255_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
