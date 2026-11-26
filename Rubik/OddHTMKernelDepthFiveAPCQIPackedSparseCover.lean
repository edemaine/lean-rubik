module

public import Rubik.OddHTMKernelDepthFiveAPCQISparseCover
public import Rubik.OddHTMKernelPackedCornerRankData
import Mathlib.Tactic

/-! Check sparse APCQI certificates with the recorded corner images and direct parity tests. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo Network WordCertificate

def allowedRawEdgeBit (corner edge : Fin 40320) (lane : Fin 24) : Bool :=
  let sameParity := phaseEvenRankMask8.testBit corner.val == phaseEvenRankMask4.testBit lane.val
  phaseEvenRankMask8.testBit edge.val == sameParity

private theorem allowedRawEdgeBit_eq (corner edge : Fin 40320) (lane : Fin 24) :
    allowedRawEdgeBit corner edge lane = (allowedRawEdgeRanks corner lane).testBit edge.val := by
  unfold allowedRawEdgeBit allowedRawEdgeRanks
  cases same : (phaseEvenRankMask8.testBit corner.val == phaseEvenRankMask4.testBit lane.val) <;>
    cases parity : phaseEvenRankMask8.testBit edge.val <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.testBit_xor, rawFullColumns,
      Nat.testBit_two_pow_sub_one, decide_eq_true edge.isLt, parity, Bool.xor_false, Bool.true_xor] <;> rfl

def APCQIRowSources.checkSparsePacked (row : APCQIRowSources) (prior : APCQIColumns) (lanes : APCQILanes)
    (corner : Fin 40320) (missing : List APCQIGap) : Bool :=
  let valid := fun s : CosetColumnSource 13 => s.checkPacked recordedCornerRankTable apcqiRecordedCorners corner
  row.columns.all valid &&
    (row.columns.any (fun s => prior s.entry s.anchor == rawFullColumns) ||
      (row.lanes.all valid &&
        ((rawFullColumns ^^^ apcqiFastColumnUnion prior row.columns) ==
          rawColumnHoleMask (missing.map Prod.fst)) &&
        missing.all fun (target, sourceRanks) =>
          let probes := row.lanes.zip sourceRanks
          probes.all (fun (source, rank) => apcqiProbeRank source target == rank.val) &&
          (List.finRange 24).all fun m =>
            !allowedRawEdgeBit corner target m ||
            (probes.any (fun (source, rank) => apcqiProbeBit source rank lanes m) ||
              (cosetRepairLane depthFiveAPCQIHolePositions corner m).testBit target.val)))

private theorem APCQIRowSources.checkSparsePacked_eq (row : APCQIRowSources) (prior : APCQIColumns)
    (lanes : APCQILanes) (corner : Fin 40320) (missing : List APCQIGap) :
    APCQIRowSources.checkSparsePacked row prior lanes corner missing = row.checkSparse prior lanes corner missing := by
  simp only [APCQIRowSources.checkSparsePacked, APCQIRowSources.checkSparse, allowedRawEdgeBit_eq,
    CosetColumnSource.checkPacked_eq recordedCornerRankTable_checked]

def checkAPCQISparsePackedCoverBlock (b : Fin 630) (block : APCQICoverBlock) (gaps : APCQIGapBlock) : Bool :=
  (List.finRange 64).all fun i =>
    let c := apcqiBlockCorner b i
    apcqiSavedSeeds.testBit c.val || APCQIRowSources.checkSparsePacked block[i.val]
      (fun j k => (apcqiSubgroupRows j k).1) (fun j k => (apcqiSubgroupRows j k).2) c gaps[i.val]

theorem checkAPCQICoverBlock_of_sparsePacked {b : Fin 630} {block : APCQICoverBlock} {gaps : APCQIGapBlock}
    (checked : checkAPCQISparsePackedCoverBlock b block gaps = true) : checkAPCQICoverBlock b block = true := by
  apply checkAPCQICoverBlock_of_sparse (b := b) (block := block) (gaps := gaps)
  simpa only [checkAPCQISparsePackedCoverBlock, checkAPCQISparseCoverBlock,
    APCQIRowSources.checkSparsePacked_eq] using checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
