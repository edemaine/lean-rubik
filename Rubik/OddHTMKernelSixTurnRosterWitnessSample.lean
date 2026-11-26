module

public import Rubik.OddHTMKernelSixTurnRosterData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem sixTurnRosterWitnessSample_checked : (List.finRange 96).all (fun i =>
    checkSixTurnRosterWord ⟨i.val, i.isLt.trans (by decide)⟩) = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
