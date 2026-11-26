module

public import Rubik.OddHTMKernelDepthSixADMPADKey
public import Rubik.OddHTMProjectedCosetWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthSixADMPADUndo : List (Fin 18) := [5, 2, 17, 14, 5, 2]

theorem depthSixADMPADUndo_correct :
    eval action (depthSixADMPADUndo.map turnAt) = (eval action (depthSixADMPADBase.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
