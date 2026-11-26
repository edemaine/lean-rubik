module

public import Rubik.OddHTMKernelDepthSixADMPADRepairPart0
public import Rubik.OddHTMKernelDepthSixADMPADRepairPart1
public import Rubik.OddHTMKernelDepthSixADMPADRepairPart2
public import Rubik.OddHTMKernelDepthSixADMPADRepairPart3
public import Rubik.OddHTMKernelDepthSixADMPADRepairPart4
public import Rubik.OddHTMKernelDepthSixADMPADRepairPart5
public import Rubik.OddHTMKernelDepthSixADMPADRepairPart6
public import Rubik.OddHTMKernelDepthSixADMPADRepairPart7
public import Rubik.OddHTMKernelDepthSixADMPADRepairPart8
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthSixADMPADRepairs : List CosetSolutionColumn :=
  depthSixADMPADRepairs0 ++
    depthSixADMPADRepairs1 ++
    depthSixADMPADRepairs2 ++
    depthSixADMPADRepairs3 ++
    depthSixADMPADRepairs4 ++
    depthSixADMPADRepairs5 ++
    depthSixADMPADRepairs6 ++
    depthSixADMPADRepairs7 ++
    depthSixADMPADRepairs8

theorem depthSixADMPADRepairs_checked :
    depthSixADMPADRepairs.all (CosetSolutionColumn.check depthSixADMPADUndo 20) = true := by
  simp only [depthSixADMPADRepairs, List.all_append,
    depthSixADMPADRepairs0_checked, depthSixADMPADRepairs1_checked, depthSixADMPADRepairs2_checked,
    depthSixADMPADRepairs3_checked, depthSixADMPADRepairs4_checked, depthSixADMPADRepairs5_checked,
    depthSixADMPADRepairs6_checked, depthSixADMPADRepairs7_checked, depthSixADMPADRepairs8_checked, Bool.and_self]

theorem depthSixADMPADRepairColumns_sound (corner : Fin 40320) :
    CosetRowSound (eval action (depthSixADMPADBase.map turnAt)) 20 corner
      (rawColumnHoleBits corner (cosetSolutionEdges depthSixADMPADRepairs corner)) :=
  cosetSolutionEdges_sound depthSixADMPADUndo_correct depthSixADMPADRepairs_checked corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
