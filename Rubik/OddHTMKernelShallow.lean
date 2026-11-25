module

public import Rubik.OddHTMRoutedPhaseRemainder
public import Rubik.OddHTMKernelCosetPoints
public import Rubik.OddHTMTranslatedCosets
import Mathlib.Tactic

/-! Two short entries into the phase-two subgroup can cover each other's exceptions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap
open PairedBitmap.Routed

def Phase17BallSound : Prop :=
  ∀ g : preservedPhase, rowCoords g ∉ radius17Exceptions → CosetHit 1 17 g.val

theorem phaseTwo_eighteen_of_ball (ball : Phase17BallSound) (g : preservedPhase) : SolvedBy 18 g.val := by
  apply WordCertificate.phaseTwo_solvedBy_eighteen_of_seventeen
  intro missing
  have h : SolvedBy 17 g.val⁻¹ := by simpa only [one_mul] using (ball g missing).2
  simpa only [inv_inv] using solvedBy_inverse h

private theorem rowBits_mem {qs : List PairedPhaseTwo.Coordinates} {q : PairedPhaseTwo.Coordinates}
    (marked : (rowBits q.1 qs).testBit (bitIndex q.2.1 q.2.2) = true) : q ∈ qs := by
  induction qs with
  | nil => simp [rowBits] at marked
  | cons a qs ih =>
    by_cases hc : a.1 = q.1
    · simp only [rowBits, hc, ite_true, Nat.testBit_or, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq] at marked
      rcases marked with same | tail
      · have he := a.2.1.isLt
        have hq := q.2.1.isLt
        unfold bitIndex at same
        have eq : a = q := Prod.ext hc (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        simp [eq]
      · exact List.mem_cons_of_mem _ (ih tail)
    · exact List.mem_cons_of_mem _ (ih (by simpa only [rowBits, hc, ite_false] using marked))

theorem exceptionBits_clear (g : preservedPhase) (missing : rowCoords g ∉ radius17Exceptions) :
    let q := PairedPhaseTwo.coords g
    (exceptionBits q.1).testBit (bitIndex q.2.1 q.2.2) = false := by
  dsimp only
  cases h : (exceptionBits (PairedPhaseTwo.coords g).1).testBit
    (bitIndex (PairedPhaseTwo.coords g).2.1 (PairedPhaseTwo.coords g).2.2)
  · rfl
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp (rowBits_mem h)
    have eq : a = rowCoords g := pairedOfLegacy_injective (he.trans (pairedOfLegacy_rowCoords g).symm)
    exact (missing (eq ▸ ha)).elim

theorem phase17Ball_of_remaining (rows : ∀ c, PairedBitmap.Routed.RowSound 17 c (remainingRow c)) :
    Phase17BallSound := by
  intro g missing
  let q := PairedPhaseTwo.coords g
  apply rows q.1 g rfl
  change (remainingRow q.1).testBit (bitIndex q.2.1 q.2.2) = true
  simp only [remainingRow, Nat.testBit_and, Nat.testBit_xor, physicalBits_marked, Bool.true_and,
    show (exceptionBits q.1).testBit (bitIndex q.2.1 q.2.2) = false from exceptionBits_clear g missing,
    Bool.xor_false]

/-- Project the recorded exception rows onto the corner and edge ranks. -/
def exceptionRowPairs : List (Fin 40320 × Fin 40320) :=
  radius17ExceptionRows.map fun (corner, edge, _) => (corner, edge)

private theorem mem_exceptionRowPairs {q : DensePhaseTwo} (hm : q ∈ radius17Exceptions) :
    (q.1, q.2.1) ∈ exceptionRowPairs := by
  obtain ⟨⟨c, e, mask⟩, row, inside⟩ := List.mem_flatMap.mp hm
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp inside
  exact List.mem_map.mpr ⟨(c, e, mask), row, rfl⟩

def translateRank (shift rank : Fin (Nat.factorial 8)) : Fin (Nat.factorial 8) :=
  letI : NeZero (Nat.factorial 8) := ⟨Nat.ne_of_gt (Nat.factorial_pos 8)⟩
  let images := unrankImages 8 shift.val
  let positions := unrankImages 8 rank.val
  Fin.ofNat _ (rankImages 8 (Vector.ofFn fun i => images[(Fin.ofNat 8 positions[i.val]).val]))

private theorem translateRank_correct (shift rank : Fin (Nat.factorial 8)) :
    translateRank shift rank = permIndex 8 ((permIndex 8).symm shift * (permIndex 8).symm rank) := by
  simp only [translateRank, unrankImages_correct, Vector.getElem_ofFn, Fin.ofNat_val_eq_self]
  rw [show (Vector.ofFn fun i => (((permIndex 8).symm shift) (((permIndex 8).symm rank) i)).val) =
      Vector.ofFn (fun i => ((((permIndex 8).symm shift) * ((permIndex 8).symm rank)) i).val) from rfl,
    rankImages_perm]
  simp

def checkShiftClearsPairs (c e : Fin 40320) : Bool :=
  exceptionRowPairs.all fun (x, y) =>
    !exceptionRowPairs.contains (translateRank c x, translateRank e y)

private theorem permRank_mul (f : preservedPhase →* Equiv.Perm (Fin 8)) (x y : preservedPhase) :
    translateRank ((permIndex 8) (f x)) ((permIndex 8) (f y)) = (permIndex 8) (f (x * y)) := by
  rw [translateRank_correct, Equiv.symm_apply_apply, Equiv.symm_apply_apply, f.map_mul]

set_option maxHeartbeats 500000 in
theorem checkShiftClearsPairs_sound {shift : preservedPhase}
    (checked : checkShiftClearsPairs (rowCoords shift).1 (rowCoords shift).2.1 = true)
    (g : preservedPhase) (missing : rowCoords g ∈ radius17Exceptions) :
    rowCoords (shift * g) ∉ radius17Exceptions := by
  have test := List.all_eq_true.mp checked _ (mem_exceptionRowPairs missing)
  change (!exceptionRowPairs.contains (translateRank (rowCoords shift).1 (rowCoords g).1,
    translateRank (rowCoords shift).2.1 (rowCoords g).2.1)) = true at test
  have corner : translateRank (rowCoords shift).1 (rowCoords g).1 = (rowCoords (shift * g)).1 :=
    permRank_mul PairedPhaseTwo.corners shift g
  have edge : translateRank (rowCoords shift).2.1 (rowCoords g).2.1 = (rowCoords (shift * g)).2.1 :=
    permRank_mul PairedPhaseTwo.edges shift g
  rw [corner, edge] at test
  intro member
  rw [List.contains_iff_mem.mpr (mem_exceptionRowPairs member)] at test
  cases test

private theorem identityEntryHit (base : List Turn) {depth : Nat} (length : base.length ≤ depth) :
    CosetHit (eval action base) depth (1 : preservedPhase).val := by
  refine cosetHit_iff.mpr ⟨(1 : preservedPhase).property.2, undo inverseTurn base, ?_, ?_⟩
  · rwa [undo_length]
  · rw [eval_undo action inverseTurn inverseTurn_action, inv_mul_cancel]
    rfl

/-- A verified pair covers a whole coset using the subgroup ball and its recorded exceptions. -/
theorem solvedBy_twenty_of_entry_pair (ball : Phase17BallSound) {base : List Turn}
    (first : base.length ≤ 3) {shift : preservedPhase} (otherHit : CosetHit (eval action base) 3 shift.val)
    (clears : ∀ g : preservedPhase, rowCoords g ∈ radius17Exceptions →
      rowCoords (shift * g) ∉ radius17Exceptions)
    {g : PositionPerm} (reachable : g ∈ cubeGroup) (phase : phaseOne g = phaseOne (eval action base)) :
    SolvedBy 20 g := by
  have firstHit := identityEntryHit base first
  apply solvedBy_of_coset_coverage (wordPosition base) _ reachable phase
  intro offset
  by_cases missing : rowCoords offset⁻¹ ∈ radius17Exceptions
  · exact cosetHit_of_translated_ball otherHit (ball _ (clears offset⁻¹ missing))
  · exact cosetHit_of_translated_ball firstHit (by simpa only [one_mul] using ball offset⁻¹ missing)

open WordCertificate in
/-- Small packed solution words and disjoint rank pairs certify a depth-three coset. -/
theorem solvedBy_twenty_of_packed_entry_pair (ball : Phase17BallSound)
    {baseLen baseCode wordLen wordCode : Nat} {q : DensePhaseTwo}
    (first : baseLen ≤ 3) (checked : checkCosetPoint 3 baseLen baseCode wordLen wordCode q = true)
    (clears : checkShiftClearsPairs q.1 q.2.1 = true) {g : PositionPerm}
    (reachable : g ∈ cubeGroup) (phase : phaseOne g = phaseOne (eval action ((decodeWord baseLen baseCode).map turnAt))) :
    SolvedBy 20 g := by
  have surj : Function.Surjective rowCoords := densePhaseTwo.surjective.comp phaseCoordinates_bijective.2
  obtain ⟨shift, hs⟩ := surj q
  apply solvedBy_twenty_of_entry_pair ball _ (checkCosetPoint_sound checked shift hs) _ reachable phase
  · simpa only [List.length_map, decodeWord_length] using first
  · apply checkShiftClearsPairs_sound
    rwa [hs]

/-- A representative of length at most two needs only the phase-two bound. -/
theorem solvedBy_twenty_of_short_base (phaseBound : ∀ p : preservedPhase, SolvedBy 18 p.val)
    {base : List Turn} (length : base.length ≤ 2) {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action base)) : SolvedBy 20 g := by
  apply solvedBy_of_coset_coverage (wordPosition base) _ reachable phase
  intro offset
  have ball : CosetHit 1 18 (offset⁻¹).val :=
    ⟨(offset⁻¹).property.2, by simpa only [Subgroup.coe_inv, inv_inv, one_mul] using phaseBound offset⟩
  exact cosetHit_of_translated_ball (identityEntryHit base length) (by simpa only [one_mul] using ball)

end Rubik.Cube.Odd.HTM
