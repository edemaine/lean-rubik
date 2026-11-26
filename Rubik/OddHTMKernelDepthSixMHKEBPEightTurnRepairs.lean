module

public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCover
public import Rubik.OddHTMKernelDepthSixMHKEBPFastWords

/-! Complete a cover by checking saved words for its remaining positions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

def checkMHKEBPEightTurnRepairCover (corner : Fin 40320)
    (sources : List (CosetColumnSource 352 × Nat)) (columnCount : Nat) (records : List Nat) : Bool :=
  checkCosetMaskedCover depthSixMHKEBPEightTurnEntryCorners depthSixMHKEBPEightTurnEntryRoute
    depthSixMHKEBPEightTurnEntryMiddle mhkebpEightTurnPrior corner
    (mhkebpSavedRepairLanes corner records) sources columnCount

set_option maxHeartbeats 1000000 in
theorem checkMHKEBPEightTurnRepairCover_sound {corner : Fin 40320}
    {sources : List (CosetColumnSource 352 × Nat)} {columnCount : Nat} {records : List Nat}
    (repairs : checkMHKEBPSavedWordsFast corner records = true)
    (covered : checkMHKEBPEightTurnRepairCover corner sources columnCount records = true) :
    CosetRowSound depthSixMHKEBPPosition 20 corner physicalBits := by
  rw [checkMHKEBPSavedWordsFast_eq] at repairs
  have laneSound : RawCosetLaneSound depthSixMHKEBPPosition 20 corner (mhkebpSavedRepairLanes corner records) := by
    intro g hc marked
    unfold mhkebpSavedRepairLanes at marked
    rw [cosetRepairLaneFast_eq] at marked
    apply cosetRepairLane_sound _ g hc marked
    simpa only [CosetSolutionWord.rows, List.map_map, Function.comp_def] using
      CosetSolutionWord.rows_sound (words := mhkebpSavedWords corner records)
        depthSixMHKEBPUndo_correct repairs corner
  exact checkCosetMaskedCover_sound
    (fun j => CosetEntryGeometry.entry_checked (depthSixMHKEBPEightTurnEntryGeometry_checked j))
    depthSixMHKEBPEightTurnEntry_fit
    (fun j i => CosetEntryGeometry.corner_correct (depthSixMHKEBPEightTurnEntryGeometry_checked j) i)
    (fun j => CosetEntryGeometry.edgeRoute_valid (depthSixMHKEBPEightTurnEntryGeometry_checked j))
    (fun j m => CosetEntryGeometry.middlePull_correct (depthSixMHKEBPEightTurnEntryGeometry_checked j) m)
    mhkebpEightTurnPrior_sound laneSound covered

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
