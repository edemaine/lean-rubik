module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch24
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup123 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart221 ++
  depthFiveMBKBMRepairPart222

theorem depthFiveMBKBMRepairGroup123_checked :
    depthFiveMBKBMRepairGroup123.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup123, List.all_append, depthFiveMBKBMRepairPart221_checked, depthFiveMBKBMRepairPart222_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
