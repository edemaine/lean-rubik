module

public import Rubik.OddHTMKernelDepthSixAHNHNAKey
public import Rubik.OddHTMKernelCosetSolutionWords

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

/-- A record stores the length, up to twenty five-bit turns, and the lane and edge ranks. -/
def decodeAHNHNARepair (corner : Fin 40320) (record : Nat) : CosetSolutionWord :=
  let edge : Fin 40320 := ⟨(record >>> 109) % 40320, Nat.mod_lt _ (by decide)⟩
  let lane : Fin 12 := ⟨((record >>> 105) &&& 15) % 12, Nat.mod_lt _ (by decide)⟩
  ⟨(corner, edge, lane), record % 32, (record >>> 5) &&& (2 ^ 100 - 1)⟩

def checkAHNHNARepairRow (corner : Fin 40320) (records : List Nat) : Bool :=
  (records.map (decodeAHNHNARepair corner)).all (CosetSolutionWord.check depthSixAHNHNAUndo 20)

def depthSixAHNHNARepairBits (corner : Fin 40320) (records : List Nat) : Nat :=
  CosetSolutionWord.rows (records.map (decodeAHNHNARepair corner)) corner

theorem depthSixAHNHNARepairBits_sound {corner : Fin 40320} {records : List Nat}
    (checked : checkAHNHNARepairRow corner records = true) :
    CosetRowSound depthSixAHNHNAPosition 20 corner (depthSixAHNHNARepairBits corner records) :=
  CosetSolutionWord.rows_sound depthSixAHNHNAUndo_correct checked corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
