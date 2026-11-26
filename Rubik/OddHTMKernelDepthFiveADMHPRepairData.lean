module

public import Rubik.OddHTMKernelDepthFiveADMHPRepairPart0
public import Rubik.OddHTMKernelDepthFiveADMHPRepairPart1
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveADMHPRepairs : Fin 40320 → List CosetSolutionColumn :=
  (chooseADMHPRepairs 29077 (fun _ => depthFiveADMHPRepairs0) (fun _ => depthFiveADMHPRepairs1))

theorem depthFiveADMHPRepairs_checked (c : Fin 40320) :
    (depthFiveADMHPRepairs c).all (CosetSolutionColumn.check depthFiveADMHPUndo 20) = true :=
  (chooseADMHPRepairs_checked (fun _ => depthFiveADMHPRepairs0_checked) (fun _ => depthFiveADMHPRepairs1_checked)) c

def depthFiveADMHPHoles (c : Fin 40320) : List (Fin 40320) :=
  cosetSolutionEdges (depthFiveADMHPRepairs c) c

theorem depthFiveADMHPHoles_sound (c : Fin 40320) :
    CosetRowSound (eval action (depthFiveADMHPBase.map turnAt)) 20 c
      (rawColumnHoleBits c (depthFiveADMHPHoles c)) :=
  cosetSolutionEdges_sound depthFiveADMHPUndo_correct (depthFiveADMHPRepairs_checked c) c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
