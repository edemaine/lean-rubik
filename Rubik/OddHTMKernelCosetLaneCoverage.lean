module

public import Rubik.OddHTMKernelCosetRawLanes

/-! Check partial lanes only in columns left open by the whole-column cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option maxRecDepth 8192

private theorem physicalRawEdgeRank (g : preservedPhase) :
    (allowedRawEdgeRanks (PairedPhaseTwo.coords g).1 (PairedPhaseTwo.coords g).2.2).testBit
      (rawEdgeRank g).val = true := by
  have c : phaseEvenRankMask8.testBit (PairedPhaseTwo.coords g).1.val = even (corners g) := by
    rw [phaseEvenRankMask8_correct]
    exact evenRankMask_testBit 8 (corners g)
  have m : phaseEvenRankMask4.testBit (PairedPhaseTwo.coords g).2.2.val = even (middle g) := by
    rw [phaseEvenRankMask4_correct]
    exact evenRankMask_testBit 4 (middle g)
  have e : phaseEvenRankMask8.testBit (rawEdgeRank g).val = even (edges g) := by
    rw [phaseEvenRankMask8_correct]
    exact evenRankMask_testBit 8 (edges g)
  have parity (a b d : Bool) (h : d = (a == b)) : (a == d) = b := by
    cases a <;> cases b <;> cases d <;> simp_all
  unfold allowedRawEdgeRanks
  rw [c, m, parity _ _ _ (middle_even g)]
  cases h : even (edges g)
  · simp only [Bool.false_eq_true, ite_false, Nat.testBit_xor, e, h, Bool.xor_false, rawFullColumns,
      Nat.testBit_two_pow_sub_one, decide_eq_true (rawEdgeRank g).isLt]
  · simp only [ite_true, e, h]

def checkCosetLaneCoverage (corner : Fin 40320) (columns : Nat)
    (lanes repairs : Fin 24 → Nat) : Bool :=
  let missing := rawFullColumns ^^^ columns
  (missing == 0) || (List.finRange 24).all fun m =>
    let required := missing &&& allowedRawEdgeRanks corner m
    if required = 0 then true else (required &&& (lanes m ||| repairs m)) == required

theorem checkCosetLaneCoverage_covered {columns : Nat} {corner : Fin 40320} {lanes repairs : Fin 24 → Nat}
    (checked : checkCosetLaneCoverage corner columns lanes repairs = true) (g : preservedPhase)
    (hc : (PairedPhaseTwo.coords g).1 = corner) :
    let m := (PairedPhaseTwo.coords g).2.2
    let e := (rawEdgeRank g).val
    columns.testBit e = true ∨ (lanes m).testBit e = true ∨ (repairs m).testBit e = true := by
  dsimp only
  let e := rawEdgeRank g
  let m := (PairedPhaseTwo.coords g).2.2
  by_cases covered : columns.testBit e.val = true
  · exact Or.inl covered
  have full : rawFullColumns.testBit e.val = true := by
    rw [rawFullColumns, Nat.testBit_two_pow_sub_one, decide_eq_true e.isLt]
  have missing : (rawFullColumns ^^^ columns).testBit e.val = true := by
    simp only [Nat.testBit_xor, full, Bool.eq_false_iff.mpr covered, Bool.xor_false]
  let needed := rawFullColumns ^^^ columns
  let required := fun j : Fin 24 => needed &&& allowedRawEdgeRanks corner j
  let laneCheck := fun j : Fin 24 => if required j = 0 then true
    else (required j &&& (lanes j ||| repairs j)) == required j
  have result : ((needed == 0) || (List.finRange 24).all laneCheck) = true := checked
  rcases (@Bool.or_eq_true_iff (needed == 0) ((List.finRange 24).all laneCheck)).mp result with h | checks
  · have zero : needed = 0 := beq_iff_eq.mp h
    change needed.testBit e.val = true at missing
    rw [zero, Nat.zero_testBit] at missing
    exact Bool.noConfusion missing
  have allowed : (allowedRawEdgeRanks corner m).testBit e.val = true := by
    rw [← hc]
    exact physicalRawEdgeRank g
  have marked : (required m).testBit e.val = true := by
    change needed.testBit e.val = true at missing
    simp only [required, Nat.testBit_and, missing, allowed, Bool.and_self]
  have nonzero : required m ≠ 0 := by
    intro zero
    rw [zero, Nat.zero_testBit] at marked
    exact Bool.noConfusion marked
  have laneResult := List.all_eq_true.mp checks m (List.mem_finRange m)
  change (if required m = 0 then true else
    (required m &&& (lanes m ||| repairs m)) == required m) = true at laneResult
  simp only [nonzero, ite_false] at laneResult
  have equality : required m &&& (lanes m ||| repairs m) = required m := beq_iff_eq.mp laneResult
  have bit := congrArg (fun mask : Nat => mask.testBit e.val) equality
  simp only [Nat.testBit_and, Nat.testBit_or, marked, Bool.true_and] at bit
  exact Or.inr (Bool.or_eq_true_iff.mp bit)

theorem checkCosetLaneCoverage_sound {base : PositionPerm} {budget columns : Nat} {corner : Fin 40320}
    {lanes repairs : Fin 24 → Nat} (whole : RawCosetColumnSound base budget corner columns)
    (laneSound : RawCosetLaneSound base budget corner lanes)
    (patch : RawCosetLaneSound base budget corner repairs)
    (checked : checkCosetLaneCoverage corner columns lanes repairs = true) :
    CosetRowSound base budget corner physicalBits := by
  intro g hc _
  rcases checkCosetLaneCoverage_covered checked g hc with column | lane | repair
  · exact whole g hc column
  · exact laneSound g hc lane
  · exact patch g hc repair

/-- Index the saved repair points in the ordinary outer-edge rank of each lane. -/
def cosetRepairLane (points : List DensePhaseTwo) (corner : Fin 40320) (m : Fin 24) : Nat :=
  rawColumnHoleMask ((points.filter fun q => (q.1 == corner) && ((pairedOfLegacy q).2.2 == m)).map
    (fun q => q.2.1))

private theorem rowBits_marked_of_mem {points : List Coordinates} {p : Coordinates} (used : p ∈ points) :
    (rowBits p.1 points).testBit (bitIndex p.2.1 p.2.2) = true := by
  induction points with
  | nil => simp at used
  | cons q rest ih =>
    rcases List.mem_cons.mp used with same | tail
    · subst q
      simp [rowBits, Nat.testBit_or]
    · by_cases hc : q.1 = p.1
      · simp only [rowBits, hc, ite_true, Nat.testBit_or, ih tail, Bool.or_true]
      · simpa only [rowBits, hc, ite_false] using ih tail

theorem cosetRepairLane_mem {corner : Fin 40320} {points : List DensePhaseTwo} {g : preservedPhase}
    (hc : (PairedPhaseTwo.coords g).1 = corner)
    (marked : (cosetRepairLane points corner (PairedPhaseTwo.coords g).2.2).testBit (rawEdgeRank g).val = true) :
    CosetBitmap.rowCoords g ∈ points := by
  have used := (rawColumnHoleMask_marked _ _).mp marked
  obtain ⟨q, filtered, hedge⟩ := List.mem_map.mp used
  obtain ⟨member, test⟩ := List.mem_filter.mp filtered
  obtain ⟨qcorner, middleEq⟩ := Bool.and_eq_true_iff.mp test
  have edgeEq : (pairedOfLegacy q).2.1 = (PairedPhaseTwo.coords g).2.1 :=
    Fin.ext (congrArg (fun e : Fin 40320 => e.val / 2) hedge)
  have coordEq : pairedOfLegacy q = PairedPhaseTwo.coords g :=
    Prod.ext ((beq_iff_eq.mp qcorner).trans hc.symm) (Prod.ext edgeEq (beq_iff_eq.mp middleEq))
  have same : q = CosetBitmap.rowCoords g :=
    pairedOfLegacy_injective (coordEq.trans (pairedOfLegacy_rowCoords g).symm)
  exact same ▸ member

theorem cosetRepairLane_marked {corner : Fin 40320} {points : List DensePhaseTwo} {g : preservedPhase}
    (hc : (PairedPhaseTwo.coords g).1 = corner)
    (marked : (cosetRepairLane points corner (PairedPhaseTwo.coords g).2.2).testBit (rawEdgeRank g).val = true) :
    (rowBits corner (points.map pairedOfLegacy)).testBit
      (bitIndex (PairedPhaseTwo.coords g).2.1 (PairedPhaseTwo.coords g).2.2) = true := by
  have belongs : PairedPhaseTwo.coords g ∈ points.map pairedOfLegacy :=
    List.mem_map.mpr ⟨CosetBitmap.rowCoords g, cosetRepairLane_mem hc marked, pairedOfLegacy_rowCoords g⟩
  exact hc ▸ rowBits_marked_of_mem belongs

theorem cosetRepairLane_sound {base : PositionPerm} {budget : Nat} {corner : Fin 40320}
    {points : List DensePhaseTwo} (proved : CosetRowSound base budget corner
      (rowBits corner (points.map pairedOfLegacy))) :
    RawCosetLaneSound base budget corner (cosetRepairLane points corner) :=
  fun g hc marked => proved g hc (cosetRepairLane_marked hc marked)

theorem checkCosetLaneCoverage_sound_except {base : PositionPerm} {budget columns : Nat} {corner : Fin 40320}
    {lanes repairs : Fin 24 → Nat} {exceptions : List DensePhaseTwo}
    (whole : RawCosetColumnSound base budget corner columns)
    (laneSound : RawCosetLaneSound base budget corner lanes)
    (patch : RawCosetLaneSound base budget corner repairs)
    (checked : checkCosetLaneCoverage corner columns lanes
      (fun m => repairs m ||| cosetRepairLane exceptions corner m) = true) :
    CosetRowSound base budget corner (physicalBits ^^^ rowBits corner (exceptions.map pairedOfLegacy)) := by
  intro g hc wanted
  rcases checkCosetLaneCoverage_covered checked g hc with column | lane | repair
  · exact whole g hc column
  · exact laneSound g hc lane
  · rw [Nat.testBit_or, Bool.or_eq_true_iff] at repair
    rcases repair with repaired | excepted
    · exact patch g hc repaired
    · have excluded := cosetRepairLane_marked hc excepted
      rw [Nat.testBit_xor, physicalBits_marked, excluded] at wanted
      exact Bool.noConfusion wanted

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
