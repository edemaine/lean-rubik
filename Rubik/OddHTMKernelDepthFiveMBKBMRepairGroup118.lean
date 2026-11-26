module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch22
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch23
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup118 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart207 ++
  depthFiveMBKBMRepairPart208 ++
  depthFiveMBKBMRepairPart209 ++
  depthFiveMBKBMRepairPart210 ++
  depthFiveMBKBMRepairPart211 ++
  depthFiveMBKBMRepairPart212 ++
  depthFiveMBKBMRepairPart213

theorem depthFiveMBKBMRepairGroup118_checked :
    depthFiveMBKBMRepairGroup118.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup118, List.all_append, depthFiveMBKBMRepairPart207_checked, depthFiveMBKBMRepairPart208_checked, depthFiveMBKBMRepairPart209_checked, depthFiveMBKBMRepairPart210_checked, depthFiveMBKBMRepairPart211_checked, depthFiveMBKBMRepairPart212_checked, depthFiveMBKBMRepairPart213_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
