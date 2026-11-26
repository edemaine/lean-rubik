module

public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnEntries
public import Rubik.OddHTMKernelCosetMaskedCover
public import Rubik.OddHTMRoutedMDMLMLayer14

/-! Combine checked MHKEBP entries of length at most eight with subgroup rows. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

def mhkebpEightTurnPrior (j : Fin 352) (c : Fin 40320) : RawMixedRow :=
  match depthSixMHKEBPEightTurnRadius j with
  | 12 => mdmlmPhaseLayer12 c
  | 13 => mdmlmPhaseLayer13 c
  | _ => mdmlmPhaseLayer14 c

theorem mhkebpEightTurnPrior_sound (j : Fin 352) (c : Fin 40320) :
    (mhkebpEightTurnPrior j c).Sound (depthSixMHKEBPEightTurnRadius j) c := by
  rcases depthSixMHKEBPEightTurnRadius_cases j with radius | radius | radius
  · simpa only [mhkebpEightTurnPrior, radius] using mdmlmPhaseLayer12_sound c
  · simpa only [mhkebpEightTurnPrior, radius] using mdmlmPhaseLayer13_sound c
  · simpa only [mhkebpEightTurnPrior, radius] using mdmlmPhaseLayer14_sound c

def checkMHKEBPEightTurnCover (corner : Fin 40320) (sources : List (CosetColumnSource 352 × Nat))
    (columnCount : Nat) : Bool :=
  checkCosetMaskedCover depthSixMHKEBPEightTurnEntryCorners depthSixMHKEBPEightTurnEntryRoute
    depthSixMHKEBPEightTurnEntryMiddle mhkebpEightTurnPrior corner (fun _ => 0) sources columnCount

theorem checkMHKEBPEightTurnCover_sound {corner : Fin 40320}
    {sources : List (CosetColumnSource 352 × Nat)} {columnCount : Nat}
    (checked : checkMHKEBPEightTurnCover corner sources columnCount = true) :
    CosetRowSound depthSixMHKEBPPosition 20 corner physicalBits := by
  have empty : RawCosetLaneSound depthSixMHKEBPPosition 20 corner (fun _ => 0) := by
    intro g _ marked
    simp at marked
  exact checkCosetMaskedCover_sound (fun j => CosetEntryGeometry.entry_checked
    (depthSixMHKEBPEightTurnEntryGeometry_checked j)) depthSixMHKEBPEightTurnEntry_fit
    (fun j i => CosetEntryGeometry.corner_correct (depthSixMHKEBPEightTurnEntryGeometry_checked j) i)
    (fun j => CosetEntryGeometry.edgeRoute_valid (depthSixMHKEBPEightTurnEntryGeometry_checked j))
    (fun j m => CosetEntryGeometry.middlePull_correct (depthSixMHKEBPEightTurnEntryGeometry_checked j) m)
    mhkebpEightTurnPrior_sound empty checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
