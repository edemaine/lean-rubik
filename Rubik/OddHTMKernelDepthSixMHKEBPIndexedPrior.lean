module

public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnRepairs
public import Rubik.OddHTMKernelIndexedMDMLM12
public import Rubik.OddHTMKernelIndexedMDMLM13
public import Rubik.OddHTMKernelIndexedMDMLM14

/-! Reuse the verified subgroup indexes when checking MHKEBP rows. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

def mhkebpIndexedPrior (j : Fin 352) (c : Fin 40320) : RawMixedRow :=
  match depthSixMHKEBPEightTurnRadius j with
  | 12 => indexedMDMLM12.lookup c
  | 13 => indexedMDMLM13.lookup c
  | _ => indexedMDMLM14.lookup c

theorem mhkebpIndexedPrior_eq (j : Fin 352) (c : Fin 40320) :
    mhkebpIndexedPrior j c = mhkebpEightTurnPrior j c := by
  rcases depthSixMHKEBPEightTurnRadius_cases j with radius | radius | radius <;>
    simp only [mhkebpIndexedPrior, mhkebpEightTurnPrior, radius, IndexedRawMixedLayer.lookup_eq]

def checkMHKEBPIndexedCover (corner : Fin 40320) (sources : List (CosetColumnSource 352 × Nat))
    (columnCount : Nat) (repairs : Fin 24 → Nat) : Bool :=
  checkCosetMaskedCover depthSixMHKEBPEightTurnEntryCorners depthSixMHKEBPEightTurnEntryRoute
    depthSixMHKEBPEightTurnEntryMiddle mhkebpIndexedPrior corner repairs sources columnCount

theorem checkMHKEBPIndexedCover_eq (corner : Fin 40320) (sources : List (CosetColumnSource 352 × Nat))
    (columnCount : Nat) (repairs : Fin 24 → Nat) :
    checkMHKEBPIndexedCover corner sources columnCount repairs =
      checkCosetMaskedCover depthSixMHKEBPEightTurnEntryCorners depthSixMHKEBPEightTurnEntryRoute
        depthSixMHKEBPEightTurnEntryMiddle mhkebpEightTurnPrior corner repairs sources columnCount := by
  have prior : mhkebpIndexedPrior = mhkebpEightTurnPrior := funext fun j => funext (mhkebpIndexedPrior_eq j)
  simp only [checkMHKEBPIndexedCover, prior]

theorem checkMHKEBPIndexedCover_sound {corner : Fin 40320}
    {sources : List (CosetColumnSource 352 × Nat)} {columnCount : Nat}
    (checked : checkMHKEBPIndexedCover corner sources columnCount (fun _ => 0) = true) :
    CosetRowSound depthSixMHKEBPPosition 20 corner physicalBits := by
  apply checkMHKEBPEightTurnCover_sound (sources := sources) (columnCount := columnCount)
  simpa only [checkMHKEBPIndexedCover_eq, checkMHKEBPEightTurnCover] using checked

def checkMHKEBPIndexedRepairCover (corner : Fin 40320) (sources : List (CosetColumnSource 352 × Nat))
    (columnCount : Nat) (records : List Nat) : Bool :=
  checkMHKEBPIndexedCover corner sources columnCount (mhkebpSavedRepairLanes corner records)

theorem checkMHKEBPIndexedRepairCover_sound {corner : Fin 40320}
    {sources : List (CosetColumnSource 352 × Nat)} {columnCount : Nat} {records : List Nat}
    (repairs : checkMHKEBPSavedWordsFast corner records = true)
    (checked : checkMHKEBPIndexedRepairCover corner sources columnCount records = true) :
    CosetRowSound depthSixMHKEBPPosition 20 corner physicalBits := by
  apply checkMHKEBPEightTurnRepairCover_sound (sources := sources) (columnCount := columnCount) repairs
  simpa only [checkMHKEBPIndexedRepairCover, checkMHKEBPIndexedCover_eq, checkMHKEBPEightTurnRepairCover] using checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
