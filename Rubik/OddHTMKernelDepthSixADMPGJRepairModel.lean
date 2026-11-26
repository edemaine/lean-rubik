module

public import Rubik.OddHTMKernelDepthSixADMPGJAxial
public import Rubik.OddHTMKernelPackedCosetRepairWord

/-! Replay individual ADMPGJ repairs as position words of at most twenty turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def depthSixADMPGJUndo : List (Fin 18) := [11, 8, 17, 14, 5, 2]

theorem depthSixADMPGJUndo_correct :
    eval action (depthSixADMPGJUndo.map turnAt) = depthSixADMPGJPosition⁻¹ := by
  unfold depthSixADMPGJPosition
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

theorem depthSixADMPGJKey_twenty_of_cover
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne depthSixADMPGJPosition → SolvedBy 20 g)
    (w : List Turn) (key : validWordKey w = depthSixADMPGJKey) : SolvedBy 20 (eval action w) :=
  solve_of_axial_record (axis := 2) (by decide +kernel) cover w key

def checkADMPGJRepairRow (corner : Fin 40320) (records : List Nat) : Bool :=
  (records.map (decodePackedCosetRepairWord corner)).all (CosetSolutionWord.check depthSixADMPGJUndo 20)

def depthSixADMPGJRepairBits (corner : Fin 40320) (records : List Nat) : Nat :=
  CosetSolutionWord.rows (records.map (decodePackedCosetRepairWord corner)) corner

theorem depthSixADMPGJRepairBits_sound {corner : Fin 40320} {records : List Nat}
    (checked : checkADMPGJRepairRow corner records = true) :
    CosetRowSound depthSixADMPGJPosition 20 corner (depthSixADMPGJRepairBits corner records) :=
  CosetSolutionWord.rows_sound depthSixADMPGJUndo_correct checked corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
