module

public import Rubik.OddHTMKernelDepthSixAHNHNAEntries
public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
public import Rubik.OddHTMKernelCosetSplitLaneCover
public import Rubik.OddHTMKernelFastRepairLanes
public import Rubik.OddHTMRoutedMDMLMLayer14

/-! Replay the AHNHNA row covers against the checked subgroup rows and repair words. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

def depthSixAHNHNAPrior (j : Fin 864) (c : Fin 40320) : RawMixedRow :=
  match depthSixAHNHNARadius j with
  | 11 => mdmlmPhaseLayer11 c
  | 12 => mdmlmPhaseLayer12 c
  | 13 => mdmlmPhaseLayer13 c
  | _ => mdmlmPhaseLayer14 c

theorem depthSixAHNHNAPrior_sound (j : Fin 864) (c : Fin 40320) :
    (depthSixAHNHNAPrior j c).Sound (depthSixAHNHNARadius j) c := by
  rcases depthSixAHNHNARadius_cases j with r | r | r | r
  · simpa only [depthSixAHNHNAPrior, r] using mdmlmPhaseLayer11_sound c
  · simpa only [depthSixAHNHNAPrior, r] using mdmlmPhaseLayer12_sound c
  · simpa only [depthSixAHNHNAPrior, r] using mdmlmPhaseLayer13_sound c
  · simpa only [depthSixAHNHNAPrior, r] using mdmlmPhaseLayer14_sound c

def ahnhnaRowRepairRecords (corner : Fin 40320) : List Nat :=
  let page : Fin 630 := ⟨corner.val / 64, by have := corner.isLt; omega⟩
  let slot : Fin 64 := ⟨corner.val % 64, Nat.mod_lt _ (by decide)⟩
  depthSixAHNHNARepairWordsAt page slot

structure AHNHNARowPacket where
  sourceCount : Nat
  columnCount : Nat
  sourceBits : Nat
  holes : Nat
  lanes : Vector (Nat × Nat) 24

def AHNHNARowPacket.source (packet : AHNHNARowPacket) (i : Nat) : CosetColumnSource 864 :=
  let record := packet.sourceBits >>> (47 * i)
  ⟨Fin.ofNat 864 (record &&& 1023), Fin.ofNat 40320 ((record >>> 10) &&& 65535),
    Fin.ofNat 16 (record >>> 26), record.testBit 30, Fin.ofNat 40320 ((record >>> 31) &&& 65535)⟩

def AHNHNARowPacket.columnIndices (packet : AHNHNARowPacket) : List Nat :=
  List.range (min packet.sourceCount packet.columnCount)

def AHNHNARowPacket.laneIndices (packet : AHNHNARowPacket) (m : Fin 24) : List Nat :=
  let (count, packed) := packet.lanes.get m
  ((List.range count).map fun i => (packed >>> (10 * i)) &&& 1023).filter (· < packet.sourceCount)

def ahnhnaRowRepairPoints (c : Fin 40320) : List DensePhaseTwo :=
  (ahnhnaRowRepairRecords c).map fun record => (decodeAHNHNARepair c record).position

def checkAHNHNARowGeometry (corner : Fin 40320) (packet : AHNHNARowPacket) : Bool :=
  (List.range packet.sourceCount).all fun i =>
    (packet.source i).checkPacked recordedCornerRankTable depthSixAHNHNAEntryCorners corner

def ahnhnaColumns (packet : AHNHNARowPacket) : Nat :=
  fastCosetColumnUnionAt depthSixAHNHNAEntryRoute (fun j c => (depthSixAHNHNAPrior j c).1)
    (packet.columnIndices.map packet.source)

def checkAHNHNARowColumns (packet : AHNHNARowPacket) : Bool :=
  rawFullColumns ^^^ ahnhnaColumns packet == packet.holes

def ahnhnaLane (packet : AHNHNARowPacket) (m : Fin 24) : Nat :=
  fastCosetLaneUnionAt depthSixAHNHNAEntryRoute depthSixAHNHNAEntryMiddle (fun j c => (depthSixAHNHNAPrior j c).2)
    m ((packet.laneIndices m).map packet.source)

def checkAHNHNARowLane (corner : Fin 40320) (packet : AHNHNARowPacket) (m : Fin 24) : Bool :=
  checkCosetLaneAgainstHoles corner packet.holes m
    (ahnhnaLane packet m ||| cosetRepairLaneFast (ahnhnaRowRepairPoints corner) corner m)

private theorem depthSixAHNHNAEntry_checked (j : Fin 864) :
    (depthSixAHNHNAEntry j).check depthSixAHNHNAOriginalBase = true :=
  CosetEntryGeometry.entry_checked (depthSixAHNHNAEntryGeometry_checked j)

private theorem depthSixAHNHNAEntryRoute_valid (j : Fin 864) :
    (depthSixAHNHNAEntryRoute j).Valid (rawEdgeMul (routedPhaseWord (depthSixAHNHNAEntry j).shift)) :=
  CosetEntryGeometry.edgeRoute_valid (depthSixAHNHNAEntryGeometry_checked j)

private theorem depthSixAHNHNAEntryMiddle_correct (j : Fin 864) (m : Fin 24) :
    depthSixAHNHNAEntryMiddle j m = (step (routedPhaseWord (depthSixAHNHNAEntry j).shift) (0, 0, m)).2.2 :=
  CosetEntryGeometry.middlePull_correct (depthSixAHNHNAEntryGeometry_checked j) m

set_option maxHeartbeats 1000000 in
theorem checkAHNHNARow_parts_sound {corner : Fin 40320} {packet : AHNHNARowPacket}
    (repairs : checkAHNHNARepairRow corner (ahnhnaRowRepairRecords corner) = true)
    (geometry : checkAHNHNARowGeometry corner packet = true)
    (columns : checkAHNHNARowColumns packet = true)
    (lanes : ∀ m, checkAHNHNARowLane corner packet m = true) :
    CosetRowSound depthSixAHNHNAPosition 20 corner physicalBits := by
  have sourceChecked (i : Nat) (inRange : i < packet.sourceCount) :
      (packet.source i).check depthSixAHNHNAEntry corner = true := by
    apply CosetColumnSource.check_of_recorded
      (images := depthSixAHNHNAEntryCorners) (entries := depthSixAHNHNAEntry)
      (fun j k => CosetEntryGeometry.corner_correct (depthSixAHNHNAEntryGeometry_checked j) k)
    have check := List.all_eq_true.mp geometry i (List.mem_range.mpr inRange)
    simpa only [CosetColumnSource.checkPacked_eq recordedCornerRankTable_checked] using check
  have checkedColumns : (packet.columnIndices.map packet.source).all
      (fun s => s.check depthSixAHNHNAEntry corner) = true := by
    apply List.all_eq_true.mpr
    intro source member
    obtain ⟨i, used, rfl⟩ := List.mem_map.mp member
    exact sourceChecked i (lt_of_lt_of_le (List.mem_range.mp used) (Nat.min_le_left _ _))
  have wide : RawCosetColumnSound depthSixAHNHNAPosition 20 corner (ahnhnaColumns packet) := by
    unfold ahnhnaColumns
    rw [fastCosetColumnUnionAt_eq depthSixAHNHNAEntry _ _ depthSixAHNHNAEntryRoute_valid]
    exact cosetColumnUnionAt_sound depthSixAHNHNAEntry_checked depthSixAHNHNAEntry_fit
      depthSixAHNHNAEntryRoute_valid (fun j c => (depthSixAHNHNAPrior_sound j c).1) checkedColumns
  have sparse : RawCosetLaneSound depthSixAHNHNAPosition 20 corner (ahnhnaLane packet) := by
    intro g hc marked
    let m := (PairedPhaseTwo.coords g).2.2
    have checkedLane : ((packet.laneIndices m).map packet.source).all
        (fun s => s.check depthSixAHNHNAEntry corner) = true := by
      apply List.all_eq_true.mpr
      intro source member
      obtain ⟨i, used, rfl⟩ := List.mem_map.mp member
      apply sourceChecked i
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp used).2
    have lane := cosetLaneUnion_sound (fun j => (depthSixAHNHNAEntry j).hit (depthSixAHNHNAEntry_checked j))
      depthSixAHNHNAEntry_fit depthSixAHNHNAEntryRoute_valid
      (fun j c => (depthSixAHNHNAPrior_sound j c).2) checkedLane
    apply lane g hc
    change (cosetLaneUnion depthSixAHNHNAEntry depthSixAHNHNAEntryRoute
      (fun j c => (depthSixAHNHNAPrior j c).2) m ((packet.laneIndices m).map packet.source)).testBit
      (rawEdgeRank g).val = true
    rw [← fastCosetLaneUnionAt_eq depthSixAHNHNAEntry _ depthSixAHNHNAEntryMiddle _
      m depthSixAHNHNAEntryRoute_valid depthSixAHNHNAEntryMiddle_correct]
    exact marked
  have repairSound : RawCosetLaneSound depthSixAHNHNAPosition 20 corner
      (cosetRepairLaneFast (ahnhnaRowRepairPoints corner) corner) := by
    intro g hc marked
    rw [cosetRepairLaneFast_eq] at marked
    apply cosetRepairLane_sound _ g hc marked
    simpa only [depthSixAHNHNARepairBits, CosetSolutionWord.rows, ahnhnaRowRepairPoints,
      List.map_map, Function.comp_def] using depthSixAHNHNARepairBits_sound repairs
  exact wide.with_saved_lane_masks (sparse.or repairSound) (beq_iff_eq.mp columns) lanes

def checkAHNHNARow (corner : Fin 40320) (packet : AHNHNARowPacket) : Bool :=
  checkAHNHNARowGeometry corner packet && checkAHNHNARowColumns packet &&
    (List.finRange 24).all (checkAHNHNARowLane corner packet)

theorem checkAHNHNARow_of_parts {corner : Fin 40320} {packet : AHNHNARowPacket}
    (geometry : checkAHNHNARowGeometry corner packet = true)
    (columns : checkAHNHNARowColumns packet = true)
    (lanes : ∀ m, checkAHNHNARowLane corner packet m = true) :
    checkAHNHNARow corner packet = true := by
  simp only [checkAHNHNARow, Bool.and_eq_true]
  exact ⟨⟨geometry, columns⟩, List.all_eq_true.mpr fun m _ => lanes m⟩

theorem checkAHNHNARow_sound {corner : Fin 40320} {packet : AHNHNARowPacket}
    (repairs : checkAHNHNARepairRow corner (ahnhnaRowRepairRecords corner) = true)
    (checked : checkAHNHNARow corner packet = true) :
    CosetRowSound depthSixAHNHNAPosition 20 corner physicalBits := by
  simp only [checkAHNHNARow, Bool.and_eq_true] at checked
  exact checkAHNHNARow_parts_sound repairs checked.1.1 checked.1.2
    (fun m => List.all_eq_true.mp checked.2 m (List.mem_finRange m))

def ahnhnaColumnSlot (b : Fin 2520) (i : Fin 16) : Fin 40320 :=
  ⟨16 * b.val + i.val, by have := b.isLt; have := i.isLt; omega⟩

abbrev AHNHNAColumnBlock := Vector AHNHNARowPacket 16

def checkAHNHNAColumnBlock (b : Fin 2520) (block : AHNHNAColumnBlock) : Bool :=
  (List.finRange 16).all fun i => checkAHNHNARow (ahnhnaColumnSlot b i) (block.get i)

theorem depthSixAHNHNA_rows_of_column_blocks (blocks : Fin 2520 → AHNHNAColumnBlock)
    (repairs : ∀ c, checkAHNHNARepairRow c (ahnhnaRowRepairRecords c) = true)
    (checked : ∀ b, checkAHNHNAColumnBlock b (blocks b) = true) (c : Fin 40320) :
    CosetRowSound depthSixAHNHNAPosition 20 c physicalBits := by
  let b : Fin 2520 := ⟨c.val / 16, by have := c.isLt; omega⟩
  let i : Fin 16 := ⟨c.val % 16, Nat.mod_lt _ (by decide)⟩
  have eq : ahnhnaColumnSlot b i = c := Fin.ext (Nat.div_add_mod _ _)
  have row := List.all_eq_true.mp (checked b) i (List.mem_finRange i)
  change checkAHNHNARow (ahnhnaColumnSlot b i) ((blocks b).get i) = true at row
  rw [eq] at row
  exact checkAHNHNARow_sound (repairs c) row

theorem depthSixAHNHNA_solved_of_column_blocks (blocks : Fin 2520 → AHNHNAColumnBlock)
    (repairs : ∀ c, checkAHNHNARepairRow c (ahnhnaRowRepairRecords c) = true)
    (checked : ∀ b, checkAHNHNAColumnBlock b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne depthSixAHNHNAPosition) : SolvedBy 20 g := by
  have base : depthSixAHNHNAPosition ∈ cubeGroup := word_mem_cubeGroup _
  apply solvedBy_of_coset_rows ⟨depthSixAHNHNAPosition, base⟩ ?_ reachable phase
  intro c q hc
  exact depthSixAHNHNA_rows_of_column_blocks blocks repairs checked c q hc (physicalBits_marked _ _)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
