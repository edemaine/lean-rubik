module

public import Rubik.OddHTMKernelDepthSixAHNHNAKey
public import Rubik.OddHTMKernelPackedCosetRepairWord

/-! Replay individual AHNHNA repairs as position words of at most twenty turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def depthSixAHNHNAOriginalBase : List (Fin 18) := [0, 7, 13, 7, 13, 0]

def depthSixAHNHNAPosition : PositionPerm := eval action (depthSixAHNHNAOriginalBase.map turnAt)

def depthSixAHNHNAUndo : List (Fin 18) := [2, 13, 7, 13, 7, 2]

theorem depthSixAHNHNAUndo_correct :
    eval action (depthSixAHNHNAUndo.map turnAt) = depthSixAHNHNAPosition⁻¹ := by
  unfold depthSixAHNHNAPosition
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

theorem depthSixAHNHNAKey_twenty_of_cover
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne depthSixAHNHNAPosition → SolvedBy 20 g)
    (w : List Turn) (key : validWordKey w = depthSixAHNHNAKey) : SolvedBy 20 (eval action w) :=
  solve_of_axial_record (axis := 14) (by decide +kernel) cover w key

def decodeAHNHNARepair (corner : Fin 40320) (record : Nat) : CosetSolutionWord :=
  decodePackedCosetRepairWord corner record

def checkAHNHNARepairRow (corner : Fin 40320) (records : List Nat) : Bool :=
  (records.map (decodeAHNHNARepair corner)).all (CosetSolutionWord.check depthSixAHNHNAUndo 20)

def depthSixAHNHNARepairBits (corner : Fin 40320) (records : List Nat) : Nat :=
  CosetSolutionWord.rows (records.map (decodeAHNHNARepair corner)) corner

theorem depthSixAHNHNARepairBits_sound {corner : Fin 40320} {records : List Nat}
    (checked : checkAHNHNARepairRow corner records = true) :
    CosetRowSound depthSixAHNHNAPosition 20 corner (depthSixAHNHNARepairBits corner records) :=
  CosetSolutionWord.rows_sound depthSixAHNHNAUndo_correct checked corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
