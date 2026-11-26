module

public import Rubik.OddHTMKernelDepthFiveMHBNGRepairPart0
public import Rubik.OddHTMKernelDepthFiveMHBNGRepairPart1
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMHBNGRepairs : Fin 40320 → List CosetSolutionColumn :=
  (chooseMHBNGRepairs 29568 (fun _ => depthFiveMHBNGRepairs0) (fun _ => depthFiveMHBNGRepairs1))

theorem depthFiveMHBNGRepairs_checked (c : Fin 40320) :
    (depthFiveMHBNGRepairs c).all (CosetSolutionColumn.check depthFiveMHBNGUndo 20) = true :=
  (chooseMHBNGRepairs_checked (fun _ => depthFiveMHBNGRepairs0_checked) (fun _ => depthFiveMHBNGRepairs1_checked)) c

def depthFiveMHBNGHoles (c : Fin 40320) : List (Fin 40320) :=
  cosetSolutionEdges (depthFiveMHBNGRepairs c) c

theorem depthFiveMHBNGHoles_sound (c : Fin 40320) :
    CosetRowSound (eval action (depthFiveMHBNGBase.map turnAt)) 20 c
      (rawColumnHoleBits c (depthFiveMHBNGHoles c)) :=
  cosetSolutionEdges_sound depthFiveMHBNGUndo_correct (depthFiveMHBNGRepairs_checked c) c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
