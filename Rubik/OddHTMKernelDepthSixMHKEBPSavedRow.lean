module

public import Rubik.OddHTMKernelDepthSixMHKEBPFirstRow

/-! Use the verified entry actions to check more MHKEBP rows. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

private theorem mhkebpSavedGeometry_checked (j : Fin 38) :
    (mhkebpFirstGeometry j).check depthSixMHKEBPBase 6 7 = true := by
  have all : (List.finRange 38).all (fun i =>
      (mhkebpFirstGeometry i).check depthSixMHKEBPBase 6 7) = true := by decide +kernel
  exact List.all_eq_true.mp all j (List.mem_finRange j)

private theorem mhkebpSavedPrior_sound (j : Fin 38) (c : Fin 40320) :
    (mhkebpFirstPrior j c).Sound (mhkebpFirstRadius j) c := by
  have bounds := CosetEntryGeometry.length_bounds (mhkebpSavedGeometry_checked j)
  have cases : mhkebpFirstRadius j = 14 ∨ mhkebpFirstRadius j = 13 := by
    unfold mhkebpFirstRadius
    omega
  rcases cases with radius | radius
  · simpa only [mhkebpFirstPrior, radius, ite_true] using mdmlmPhaseLayer14_sound c
  · simpa only [mhkebpFirstPrior, radius, show (13 : Nat) ≠ 14 by decide, ite_false] using
      mdmlmPhaseLayer13_sound c

def mhkebpSavedWords (corner : Fin 40320) (records : List Nat) : List CosetSolutionWord :=
  records.map (decodePackedCosetRepairWord corner)

def checkMHKEBPSavedWords (corner : Fin 40320) (records : List Nat) : Bool :=
  (mhkebpSavedWords corner records).all (CosetSolutionWord.check depthSixMHKEBPUndo 20)

def mhkebpSavedRepairLanes (corner : Fin 40320) (records : List Nat) : Fin 24 → Nat :=
  cosetRepairLaneFast ((mhkebpSavedWords corner records).map CosetSolutionWord.position) corner

def checkMHKEBPSavedCoverage (corner : Fin 40320) (sources : List (CosetColumnSource 38))
    (records : List Nat) : Bool :=
  checkCosetMaskedCover (fun j => (mhkebpFirstGeometry j).cornerImage)
    (fun j => (mhkebpFirstGeometry j).edgeRoute) (fun j => (mhkebpFirstGeometry j).middlePull)
    mhkebpFirstPrior corner (mhkebpSavedRepairLanes corner records)
    (sources.map (·, 0)) sources.length

set_option maxHeartbeats 1000000 in
theorem checkMHKEBPSavedRow_sound {corner : Fin 40320} {sources : List (CosetColumnSource 38)}
    {records : List Nat} (repairs : checkMHKEBPSavedWords corner records = true)
    (cover : checkMHKEBPSavedCoverage corner sources records = true) :
    CosetRowSound depthSixMHKEBPPosition 20 corner physicalBits := by
  have fit (j : Fin 38) : (mhkebpFirstGeometry j).entry.moves.length + mhkebpFirstRadius j ≤ 20 := by
    have bounds := CosetEntryGeometry.length_bounds (mhkebpSavedGeometry_checked j)
    unfold mhkebpFirstRadius
    omega
  have laneSound : RawCosetLaneSound depthSixMHKEBPPosition 20 corner (mhkebpSavedRepairLanes corner records) := by
    intro g hc marked
    unfold mhkebpSavedRepairLanes at marked
    rw [cosetRepairLaneFast_eq] at marked
    apply cosetRepairLane_sound _ g hc marked
    simpa only [CosetSolutionWord.rows, List.map_map, Function.comp_def] using
      CosetSolutionWord.rows_sound (words := mhkebpSavedWords corner records)
        depthSixMHKEBPUndo_correct repairs corner
  exact checkCosetMaskedCover_sound
    (fun j => CosetEntryGeometry.entry_checked (mhkebpSavedGeometry_checked j)) fit
    (fun j => CosetEntryGeometry.corner_correct (mhkebpSavedGeometry_checked j))
    (fun j => CosetEntryGeometry.edgeRoute_valid (mhkebpSavedGeometry_checked j))
    (fun j => CosetEntryGeometry.middlePull_correct (mhkebpSavedGeometry_checked j))
    mhkebpSavedPrior_sound laneSound cover

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
