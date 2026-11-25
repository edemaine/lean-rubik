module

public import Rubik.OddHTMRoutedPhaseRawColumns
import Mathlib.Tactic

/-! A coset row can use full outer-edge columns and a small list of holes. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo

def rawFullColumns : Nat := 2 ^ 40320 - 1

def rawColumnHoleMask : List (Fin 40320) → Nat
  | [] => 0
  | e :: tail => (2 ^ e.val) ||| rawColumnHoleMask tail

theorem rawColumnHoleMask_marked (edges : List (Fin 40320)) (e : Fin 40320) :
    (rawColumnHoleMask edges).testBit e.val = true ↔ e ∈ edges := by
  induction edges with
  | nil => simp [rawColumnHoleMask]
  | cons first rest ih =>
    simp only [rawColumnHoleMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, ih,
      List.mem_cons, decide_eq_true_eq, Fin.ext_iff]
    tauto

def rawColumnHoleBits (corner : Fin 40320) (edges : List (Fin 40320)) : Nat :=
  rowBits corner ((edges.flatMap fun e => (List.finRange 12).map fun m => (corner, e, m)).map pairedOfLegacy)

private theorem rowBits_marks_member {points : List Coordinates} {p : Coordinates} (mem : p ∈ points) :
    (rowBits p.1 points).testBit (bitIndex p.2.1 p.2.2) = true := by
  induction points with
  | nil => simp at mem
  | cons q rest ih =>
    rcases List.mem_cons.mp mem with equal | later
    · subst q
      simp [rowBits, Nat.testBit_or]
    · by_cases corner : q.1 = p.1
      · simp only [rowBits, corner, ite_true, Nat.testBit_or, ih later, Bool.or_true]
      · simpa only [rowBits, corner, ite_false] using ih later

theorem rawColumnHoleBits_marked {corner : Fin 40320} {g : preservedPhase}
    {edges : List (Fin 40320)} (hc : (PairedPhaseTwo.coords g).1 = corner) (he : rawEdgeRank g ∈ edges) :
    (rawColumnHoleBits corner edges).testBit (bitIndex (PairedPhaseTwo.coords g).2.1
      (PairedPhaseTwo.coords g).2.2) = true := by
  let q := CosetBitmap.rowCoords g
  have qcorner : q.1 = corner := hc
  have qedge : q.2.1 = rawEdgeRank g := rfl
  have leg : q ∈ edges.flatMap (fun e => (List.finRange 12).map fun m => (corner, e, m)) := by
    apply List.mem_flatMap.mpr
    refine ⟨rawEdgeRank g, he, List.mem_map.mpr ⟨q.2.2, List.mem_finRange _, ?_⟩⟩
    exact Prod.ext qcorner.symm (Prod.ext qedge.symm rfl)
  have member : pairedOfLegacy q ∈
      (edges.flatMap (fun e => (List.finRange 12).map fun m => (corner, e, m))).map pairedOfLegacy :=
    List.mem_map.mpr ⟨q, leg, rfl⟩
  rw [show q = CosetBitmap.rowCoords g from rfl, pairedOfLegacy_rowCoords] at member
  unfold rawColumnHoleBits
  rw [← hc] at member ⊢
  exact rowBits_marks_member member

private theorem rowBits_mono {c : Fin 40320} {points larger : List Coordinates}
    (subset : ∀ p ∈ points, p ∈ larger) {i : Nat}
    (marked : (rowBits c points).testBit i = true) :
    (rowBits c larger).testBit i = true := by
  induction points with
  | nil => simp [rowBits] at marked
  | cons p rest ih =>
    have tail (h : (rowBits c rest).testBit i = true) :
        (rowBits c larger).testBit i = true :=
      ih (fun q hq => subset q (List.mem_cons_of_mem _ hq)) h
    by_cases corner : p.1 = c
    · simp only [rowBits, corner, ite_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq] at marked
      rcases marked with eq | rest
      · rw [← eq, ← corner]
        exact rowBits_marks_member (subset p List.mem_cons_self)
      · exact tail rest
    · exact tail (by simpa only [rowBits, corner, ite_false] using marked)

theorem rawColumnHoleBits_sound_of_positions {base : PositionPerm} {budget : Nat} {c : Fin 40320}
    {holes : List (Fin 40320)} {positions : List DensePhaseTwo}
    (known : CosetRowSound base budget c (rowBits c (positions.map pairedOfLegacy)))
    (covered : ∀ e ∈ holes, ∀ m : Fin 12, (c, e, m) ∈ positions) :
    CosetRowSound base budget c (rawColumnHoleBits c holes) := by
  intro g hc marked
  apply known g hc
  apply rowBits_mono _ marked
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨e, he, row⟩ := List.mem_flatMap.mp hq
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp row
  exact List.mem_map_of_mem (covered e he m)

theorem RawCosetColumnSound.or {base : PositionPerm} {budget a b : Nat} {corner : Fin 40320}
    (first : RawCosetColumnSound base budget corner a) (second : RawCosetColumnSound base budget corner b) :
    RawCosetColumnSound base budget corner (a ||| b) := by
  intro p hc marked
  rw [Nat.testBit_or] at marked
  exact (Bool.or_eq_true_iff.mp marked).elim (first p hc) (second p hc)

theorem RawCosetColumnSound.with_holes {base : PositionPerm} {budget columns : Nat} {corner : Fin 40320}
    {holes : List (Fin 40320)} (shared : RawCosetColumnSound base budget corner columns)
    (remainder : CosetRowSound base budget corner (rawColumnHoleBits corner holes))
    (coverage : columns ||| rawColumnHoleMask holes = rawFullColumns) :
    CosetRowSound base budget corner physicalBits := by
  intro g hc _
  let e := rawEdgeRank g
  have h := congrArg (fun n : Nat => n.testBit e.val) coverage
  rw [Nat.testBit_or, rawFullColumns, Nat.testBit_two_pow_sub_one, decide_eq_true e.isLt] at h
  rcases Bool.or_eq_true_iff.mp h with covered | hole
  · exact shared g hc covered
  · exact remainder g hc (rawColumnHoleBits_marked hc ((rawColumnHoleMask_marked holes e).mp hole))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
