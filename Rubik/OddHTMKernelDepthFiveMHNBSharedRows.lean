module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows
public import Rubik.OddHTMKernelCosetMaskedCover
public import Rubik.OddHTMKernelFastRepairLanes
import Mathlib.Tactic

/-! The two MHNB cosets share one column and lane cover with checked words at its gaps. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

theorem mhnbSharedRepairPositions_eq (m : Fin 2) :
    (mhnbFamilyRepairWords m).map CosetSolutionWord.position =
      (mhnbFamilyRepairWords 0).map CosetSolutionWord.position := by
  fin_cases m
  · rfl
  · decide +kernel

def mhnbSharedRepairs (corner : Fin 40320) (needed : Bool) : Fin 24 → Nat :=
  if needed then cosetRepairLaneFast ((mhnbFamilyRepairWords 0).map CosetSolutionWord.position) corner
  else fun _ => 0

theorem mhnbSharedRepairs_sound (m : Fin 2) (corner : Fin 40320) (needed : Bool) :
    RawCosetLaneSound (mhnbFamilyPosition m) 20 corner (mhnbSharedRepairs corner needed) := by
  intro g hc marked
  cases needed
  · simp [mhnbSharedRepairs] at marked
  · simp [mhnbSharedRepairs] at marked
    rw [← mhnbSharedRepairPositions_eq m, cosetRepairLaneFast_eq] at marked
    apply cosetRepairLane_sound _ g hc marked
    simpa only [CosetSolutionWord.rows, List.map_map, Function.comp_def] using
      mhnbFamilyRepairWords_sound m corner

def checkMHNBSharedRow (prior : Fin 85 → Fin 40320 → RawMixedRow)
    (corner : Fin 40320) (records : List (CosetColumnSource 85 × Nat))
    (columnCount : Nat) (repairs : Bool) : Bool :=
  checkCosetMaskedCover mhnbSharedCorners mhnbSharedColumnRoute mhnbSharedLanePull prior corner
    (mhnbSharedRepairs corner repairs) records columnCount

theorem checkMHNBSharedRow_sound (m : Fin 2) {prior : Fin 85 → Fin 40320 → RawMixedRow}
    {corner : Fin 40320} {records : List (CosetColumnSource 85 × Nat)} {columnCount : Nat} {repairs : Bool}
    (earlier : ∀ j c, (prior j c).Sound (mhnbSharedRadius j) c)
    (checked : checkMHNBSharedRow prior corner records columnCount repairs = true) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  checkCosetMaskedCover_sound (base := mhnbFamilyBase m) (entries := mhnbFamilyEntry m)
    (mhnbFamilyEntry_checked m) (mhnbFamilyEntry_fit m) (mhnbSharedCorners_correct m)
    (mhnbSharedColumnRoute_valid m) (mhnbSharedLanePull_correct m)
    earlier (mhnbSharedRepairs_sound m corner repairs) checked

def mhnbBasePrior (j : Fin 85) (corner : Fin 40320) : RawMixedRow :=
  match mhnbSharedRadius j with
  | 12 => mdmlmPhaseLayer12 corner
  | 13 => mdmlmPhaseLayer13 corner
  | 14 => mdmlmPhaseLayer14 corner
  | _ => mdmlmPhaseLayer15 corner

theorem mhnbBasePrior_sound (j : Fin 85) (corner : Fin 40320) :
    (mhnbBasePrior j corner).Sound (mhnbSharedRadius j) corner := by
  rcases mhnbSharedRadius_cases j with budget | budget | budget | budget
  · simpa only [mhnbBasePrior, budget] using mdmlmPhaseLayer12_sound corner
  · simpa only [mhnbBasePrior, budget] using mdmlmPhaseLayer13_sound corner
  · simpa only [mhnbBasePrior, budget] using mdmlmPhaseLayer14_sound corner
  · simpa only [mhnbBasePrior, budget] using mdmlmPhaseLayer15_sound corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
