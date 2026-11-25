module

public import Rubik.OddHTMRoutedPhaseRawLanes
public import Rubik.OddHTMRoutedPhaseParityPlanes
public import Rubik.OddHTMKernelRawCosetColumnCover
import Mathlib.Tactic

/-! Lane data rebuilds the full columns whose positions use different moves. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option maxRecDepth 8192

def allowedRawEdgeRanks (corner : Fin 40320) (lane : Fin 24) : Nat :=
  if phaseEvenRankMask8.testBit corner.val == phaseEvenRankMask4.testBit lane.val then
    phaseEvenRankMask8
  else rawFullColumns ^^^ phaseEvenRankMask8

private theorem allowedRawEdgeRanks_marked (g : preservedPhase) :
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
  have flip (a b d : Bool) (h : d = (a == b)) : (a == d) = b := by
    cases a <;> cases b <;> cases d <;> simp_all
  unfold allowedRawEdgeRanks
  rw [c, m, flip _ _ _ (middle_even g)]
  cases parity : even (edges g)
  · simp only [Bool.false_eq_true, ite_false, Nat.testBit_xor, e, parity, Bool.xor_false, rawFullColumns,
      Nat.testBit_two_pow_sub_one, decide_eq_true (rawEdgeRank g).isLt]
  · simp only [ite_true, e, parity]

def checkRawColumnsInLanes (corner : Fin 40320) (columns : Nat) (lanes : RawLanes) : Bool :=
  (List.finRange 24).all fun m =>
    let needed := columns &&& allowedRawEdgeRanks corner m
    (needed &&& lanes[m.val]) == needed

theorem RawLaneSound.columns {r bits : Nat} {c : Fin 40320} {lanes : RawLanes}
    (sound : RawLaneSound r c lanes) (checked : checkRawColumnsInLanes c bits lanes = true) :
    RawColumnSound r c bits := by
  intro g hc marked
  let lane := (PairedPhaseTwo.coords g).2.2
  let e := rawEdgeRank g
  have allowed : (allowedRawEdgeRanks c lane).testBit e.val = true := by
    rw [← hc]
    exact allowedRawEdgeRanks_marked g
  have cert := List.all_eq_true.mp checked lane (List.mem_finRange lane)
  have bitsEq := congrArg (fun n : Nat => n.testBit e.val) (beq_iff_eq.mp cert)
  change bits.testBit e.val = true at marked
  simp only [Nat.testBit_and, allowed, marked, Bool.true_and] at bitsEq
  exact sound g hc bitsEq

abbrev RawMixedRow := Nat × RawLanes

def RawMixedRow.Sound (r : Nat) (c : Fin 40320) (row : RawMixedRow) : Prop :=
  RawColumnSound r c row.1 ∧ RawLaneSound r c row.2

structure RawMixedReplayRow where
  scalar : RawColumnReplayRow
  lane : RawLaneReplayRow
  fallbackColumns : Nat

def RawMixedReplayRow.view (row : RawMixedReplayRow) : RawMixedRow :=
  (row.scalar.columns, row.lane.lanes)

def RawMixedReplayRow.check (row : RawMixedReplayRow) (prior : Fin 40320 → RawMixedRow) : Bool :=
  (row.lane.corner == row.scalar.corner) &&
    row.lane.check (fun c => mergeRawColumns (prior c).1 (prior c).2) &&
    checkRawColumnsInLanes row.lane.corner row.fallbackColumns row.lane.lanes &&
    row.scalar.check phaseRawMoveRoute phaseRawOrbitRoute (fun c => (prior c).1) row.fallbackColumns

theorem RawMixedReplayRow.sound {r : Nat} {row : RawMixedReplayRow} {prior : Fin 40320 → RawMixedRow}
    (proved : ∀ c, (prior c).Sound r c) (checked : row.check prior = true) :
    row.view.Sound (r+1) row.scalar.corner := by
  simp only [RawMixedReplayRow.check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨corner, lane⟩, fallback⟩, scalar⟩ := checked
  have lanes := RawLaneReplayRow.sound (fun c => (proved c).1.merge_lanes (proved c).2) lane
  have fallbackSound : RawColumnSound (r+1) row.scalar.corner row.fallbackColumns := by
    rw [← beq_iff_eq.mp corner]
    exact lanes.columns fallback
  have shared := RawColumnReplayRow.sound phaseRawMoveRoute_valid phaseRawOrbitRoute_valid
    (fun c => (proved c).1) fallbackSound scalar
  exact ⟨shared, beq_iff_eq.mp corner ▸ lanes⟩

def savedRawMixedLayer (rows : List RawMixedReplayRow) (corner : Fin 40320) : RawMixedRow :=
  ((rows.find? fun r => r.scalar.corner == corner).map RawMixedReplayRow.view).getD (0, Vector.replicate 24 0)

theorem savedRawMixedLayer_sound {r : Nat} {rows : List RawMixedReplayRow} {prior : Fin 40320 → RawMixedRow}
    (proved : ∀ c, (prior c).Sound r c) (checked : rows.all (fun row => row.check prior) = true)
    (corner : Fin 40320) : (savedRawMixedLayer rows corner).Sound (r+1) corner := by
  unfold savedRawMixedLayer
  cases found : rows.find? (fun r => r.scalar.corner == corner) with
  | none =>
    refine ⟨?_, RawLaneSound.zero _ _⟩
    intro g _ mark
    simp at mark
  | some row =>
    have used := List.mem_of_find?_eq_some found
    have same := beq_iff_eq.mp (List.find?_some
      (p := fun r : RawMixedReplayRow => r.scalar.corner == corner) found)
    exact same ▸ RawMixedReplayRow.sound proved (List.all_eq_true.mp checked row used)

def rawLanesWithFallback (corner : Fin 40320) (fallback : Nat) (extra : RawLanes) : RawLanes :=
  Vector.ofFn fun m => (fallback &&& allowedRawEdgeRanks corner m) ||| extra[m.val]

def chooseRawMixedBatch (cut : Nat) (low high : Fin 40320 → RawMixedRow) (corner : Fin 40320) :
    RawMixedRow :=
  if corner.val < cut then low corner else high corner

theorem chooseRawMixedBatch_sound {r cut : Nat} {low high : Fin 40320 → RawMixedRow}
    (left : ∀ c, (low c).Sound r c) (right : ∀ c, (high c).Sound r c) (corner : Fin 40320) :
    (chooseRawMixedBatch cut low high corner).Sound r corner := by
  unfold chooseRawMixedBatch
  split
  · exact left corner
  · exact right corner

def initialRawMixedLayer (corner : Fin 40320) : RawMixedRow :=
  (0, Vector.ofFn fun m => if corner = 0 ∧ m = 0 then 1 else 0)

theorem initialRawMixedLayer_sound (corner : Fin 40320) :
    (initialRawMixedLayer corner).Sound 0 corner := by
  constructor
  · intro g _ mark
    simp [initialRawMixedLayer] at mark
  · intro g hc mark
    simp only [initialRawMixedLayer, Vector.getElem_ofFn, Fin.eta] at mark
    have zero : corner = 0 ∧ (PairedPhaseTwo.coords g).2.2 = 0 := by
      by_contra empty
      simp only [empty, ite_false, Nat.zero_testBit, Bool.false_eq_true] at mark
    rw [ite_eq_left zero] at mark
    have he : (rawEdgeRank g).val = 0 := by
      change (2 ^ 0 : Nat).testBit (rawEdgeRank g).val = true at mark
      exact (of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using mark :
        decide (0 = (rawEdgeRank g).val) = true)).symm
    have e : (PairedPhaseTwo.coords g).2.1 = 0 := by
      apply Fin.ext
      change (rawEdgeRank g).val / 2 = 0
      rw [he]
    have home : PairedPhaseTwo.coords (1 : preservedPhase) = (0, 0, 0) := by decide +kernel
    have same : g = 1 :=
      coords_injective ((Prod.ext (hc.trans zero.1) (Prod.ext e zero.2)).trans home.symm)
    subst g
    exact cosetHit_iff.mpr ⟨(1 : preservedPhase).property.2, [], by simp, by simp⟩

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
