module

public import Rubik.OddHTMKernelCosetCornerCover
public import Rubik.OddHTMRoutedPhaseSavedLanes
import Mathlib.Tactic

/-! Replay translated coset coverage directly on the saved middle-edge lanes. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo
set_option maxRecDepth 2048

def cosetFullLane : Nat := 2 ^ 20160 - 1

private theorem fullLane_marked (e : Fin 20160) : cosetFullLane.testBit e.val = true := by
  rw [cosetFullLane, Nat.testBit_two_pow_sub_one, decide_eq_true e.isLt]

private theorem testBit_packSaved (row : SavedLanes) (e : Fin 20160) (m : Fin 24) :
    (packSavedLanes row).testBit (bitIndex e m) = (savedLane row m).testBit e.val := by
  rw [← laneAt_packSavedLanes]
  simp only [laneAt, bitIndex, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    decide_eq_true e.isLt, Bool.true_and]

/-- Accept a full source lane immediately. Otherwise route the contributing lanes until
their union is full. -/
def coverCosetLane (middle : Fin 24) : Nat → List (RowPull × SavedLanes) → Bool
  | bits, [] => bits == cosetFullLane
  | bits, (pull, row) :: rest =>
    let lane := savedLane row (pull.middle middle)
    if bits == cosetFullLane || lane == cosetFullLane then true
    else
      let moved := if lane = 0 then 0 else applyLaneRoute pull.edge lane % 2 ^ 20160
      coverCosetLane middle (bits ||| moved) rest

private theorem routeSaved_testBit {pull : RowPull} {a : preservedPhase} (valid : pull.Valid a)
    (row : SavedLanes) (e : Fin 20160) (m : Fin 24) :
    (pull.moveLane (packSavedLanes row) m).testBit e.val =
      (pull.apply (packSavedLanes row)).testBit (bitIndex e m) := by
  rw [← pull.applyByLane_eq valid]
  unfold RowPull.applyByLane bitIndex
  rw [packRows_testBit _ _ _ _ e.isLt]
  have hi : m.val < ((List.finRange 24).map (pull.moveLane (packSavedLanes row))).length := by simp
  rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_map, List.getElem_finRange]
  rfl

private theorem coverLane_sound (e : Fin 20160) (m : Fin 24) (bits : Nat)
    (sources : List (RowPull × SavedLanes)) (valid : ∀ s ∈ sources, ∃ a, s.1.Valid a)
    (checked : coverCosetLane m bits sources = true) :
    bits.testBit e.val = true ∨
      ∃ s ∈ sources, (s.1.apply (packSavedLanes s.2)).testBit (bitIndex e m) = true := by
  induction sources generalizing bits with
  | nil =>
    left
    rw [beq_iff_eq.mp checked]
    exact fullLane_marked e
  | cons s rest ih =>
    obtain ⟨pull, row⟩ := s
    obtain ⟨a, ha⟩ := valid (pull, row) List.mem_cons_self
    let lane := savedLane row (pull.middle m)
    change (if bits == cosetFullLane || lane == cosetFullLane then true else
        coverCosetLane m (bits ||| if lane = 0 then 0 else applyLaneRoute pull.edge lane % 2 ^ 20160)
          rest) = true at checked
    by_cases hb : bits = cosetFullLane
    · exact Or.inl (hb.symm ▸ fullLane_marked e)
    by_cases hm : lane = cosetFullLane
    · right
      refine ⟨(pull, row), List.mem_cons_self, ?_⟩
      rw [RowPull.apply_testBit ha _ (0, e, m), testBit_packSaved, ← ha.middle (0, e, m)]
      change lane.testBit (step a (0, e, m)).2.1.val = true
      rw [hm]
      exact fullLane_marked _
    simp only [beq_eq_false_iff_ne.mpr hb, beq_eq_false_iff_ne.mpr hm, Bool.or_self,
      Bool.false_eq_true, ite_false] at checked
    rcases ih _ (fun t ht => valid t (List.mem_cons_of_mem _ ht)) checked with hit | ⟨t, ht, hit⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at hit
      rcases hit with old | moved
      · exact Or.inl old
      right
      refine ⟨(pull, row), List.mem_cons_self, ?_⟩
      rw [← routeSaved_testBit ha]
      simpa only [RowPull.moveLane, laneAt_packSavedLanes] using moved
    · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, hit⟩

/-- Check each lane against the point witnesses and the translated saved rows. -/
def checkCosetLanes (points : Nat) (sources : List (RowPull × SavedLanes)) : Bool :=
  (List.finRange 24).all fun m => coverCosetLane m (laneAt points m) sources

/-- The checker may skip coordinates outside the requested bitmap. -/
def checkCosetLanesFor (wanted points : Nat) (sources : List (RowPull × SavedLanes)) : Bool :=
  checkCosetLanes (points ||| (physicalBits ^^^ (physicalBits &&& wanted))) sources

theorem CosetRowSound.of_checked_lanes_for {base : PositionPerm} {budget wanted points : Nat}
    {corner : Fin 40320} {sources : List (RowPull × SavedLanes)}
    (initial : CosetRowSound base budget corner points)
    (valid : ∀ s ∈ sources, TranslatedRowSound base budget corner (s.1, packSavedLanes s.2))
    (checked : checkCosetLanesFor wanted points sources = true) : CosetRowSound base budget corner wanted := by
  intro g hc marked
  let q := PairedPhaseTwo.coords g
  let initialBits := points ||| (physicalBits ^^^ (physicalBits &&& wanted))
  have hx := List.all_eq_true.mp checked q.2.2 (List.mem_finRange q.2.2)
  have moves : ∀ s ∈ sources, ∃ a, s.1.Valid a := by
    intro s hs
    obtain ⟨a, _, _, _, h, _, _⟩ := valid s hs
    exact ⟨a, h⟩
  rcases coverLane_sound q.2.1 q.2.2 (laneAt initialBits q.2.2) sources moves hx with point | ⟨s, hs, hit⟩
  · have bounded : q.2.1.val < 20160 := q.2.1.isLt
    simp only [laneAt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true bounded,
      Bool.true_and] at point
    change initialBits.testBit (bitIndex q.2.1 q.2.2) = true at point
    change wanted.testBit (bitIndex q.2.1 q.2.2) = true at marked
    simp only [initialBits, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, physicalBits_marked,
      Bool.true_and, marked, Bool.xor_self, Bool.or_false] at point
    exact initial g hc point
  · obtain ⟨_, _, _, entry, move, row, fit⟩ := valid s hs
    exact ((row.translated entry move).mono fit) g hc hit

theorem CosetRowSound.of_checked_lanes_with_points {base : PositionPerm} {budget points : Nat}
    {corner : Fin 40320} {sources : List (RowPull × SavedLanes)}
    (initial : CosetRowSound base budget corner points)
    (valid : ∀ s ∈ sources, TranslatedRowSound base budget corner (s.1, packSavedLanes s.2))
    (checked : checkCosetLanes points sources = true) : CosetRowSound base budget corner physicalBits := by
  apply CosetRowSound.of_checked_lanes_for initial valid
  simpa only [checkCosetLanesFor, Nat.and_self, Nat.xor_self, Nat.or_zero] using checked

/-- Check that the saved sources cover every lane of a coset row. -/
def checkFullCosetLanes (sources : List (RowPull × SavedLanes)) : Bool :=
  (List.finRange 24).all fun m => coverCosetLane m 0 sources

theorem CosetRowSound.of_checked_lanes {base : PositionPerm} {budget : Nat} {corner : Fin 40320}
    {sources : List (RowPull × SavedLanes)}
    (valid : ∀ s ∈ sources, TranslatedRowSound base budget corner (s.1, packSavedLanes s.2))
    (checked : checkFullCosetLanes sources = true) : CosetRowSound base budget corner physicalBits := by
  have empty : CosetRowSound base budget corner 0 := by
    intro g hc marked
    simp at marked
  apply CosetRowSound.of_checked_lanes_with_points empty valid
  simpa only [checkCosetLanes, checkFullCosetLanes, laneAt, Nat.zero_shiftRight, Nat.zero_mod] using checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
