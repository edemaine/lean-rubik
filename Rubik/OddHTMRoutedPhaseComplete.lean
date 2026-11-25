module

public import Rubik.OddHTMRoutedPhaseLayer
public import Rubik.OddHTMKernelPhaseCover
public import Rubik.OddHTMPairedBridge
public import Rubik.OddHTMPhaseTwoExceptionWords
import Rubik.OddHTMSymmetry
import Rubik.OddHTMVerify
import Mathlib.Tactic

/-! A seventeen-turn row need only cover positions outside the recorded
exceptions, which already have checked eighteen-turn words. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo

def pairedOfLegacy (q : DensePhaseTwo) : Coordinates :=
  (q.1, ⟨q.2.1.val / 2, by have := q.2.1.isLt; omega⟩,
    restoreMiddle
      (even ((permIndex 8).symm q.1) == even ((permIndex 8).symm q.2.1)) q.2.2)

theorem pairedOfLegacy_rowCoords (p : preservedPhase) :
    pairedOfLegacy (CosetBitmap.rowCoords p) = PairedPhaseTwo.coords p := by
  have hc : (CosetBitmap.rowCoords p).1 = (permIndex 8) (corners p) := rfl
  have he : (CosetBitmap.rowCoords p).2.1 = (permIndex 8) (edges p) := rfl
  have hfirst : (CosetBitmap.rowCoords p).1 = (PairedPhaseTwo.coords p).1 := rfl
  have hsecond : ((pairedOfLegacy (CosetBitmap.rowCoords p)).2.1) =
      (PairedPhaseTwo.coords p).2.1 := rfl
  refine Prod.ext hfirst (Prod.ext hsecond ?_)
  simp only [pairedOfLegacy, hc, he, Equiv.symm_apply_apply, ← middle_even,
    ← projectMiddle_coords]
  let lane := (PairedPhaseTwo.coords p).2.2
  have hs : even ((permIndex 4).symm lane) = even (middle p) := by
    change even ((permIndex 4).symm ((permIndex 4) (middle p))) = even (middle p)
    rw [Equiv.symm_apply_apply]
  exact hs ▸ restoreMiddle_project lane

theorem pairedOfLegacy_injective : Function.Injective pairedOfLegacy := by
  have hsurj : Function.Surjective CosetBitmap.rowCoords :=
    densePhaseTwo.surjective.comp phaseCoordinates_bijective.2
  intro a b h
  obtain ⟨p, rfl⟩ := hsurj a
  obtain ⟨q, rfl⟩ := hsurj b
  rw [pairedOfLegacy_rowCoords, pairedOfLegacy_rowCoords] at h
  exact congrArg CosetBitmap.rowCoords (coords_injective h)

def rowBits (corner : Fin 40320) : List Coordinates → Nat
  | [] => 0
  | q :: rest =>
    let tail := rowBits corner rest
    if q.1 = corner then (2 ^ bitIndex q.2.1 q.2.2) ||| tail else tail

private theorem mem_of_rowBits {qs : List Coordinates} {c : Fin 40320}
    {e : Fin 20160} {m : Fin 24} (h : (rowBits c qs).testBit (bitIndex e m) = true) :
    (c, e, m) ∈ qs := by
  induction qs with
  | nil => simp [rowBits] at h
  | cons q qs ih =>
    by_cases hc : q.1 = c
    · simp only [rowBits, hc, ite_true, Nat.testBit_or, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with he | h
      · have hq := q.2.1.isLt
        have hb := e.isLt
        unfold bitIndex at he
        have heq : q.2.1 = e := Fin.ext (by omega)
        have hmq : q.2.2 = m := Fin.ext (by omega)
        have hEq : q = (c, e, m) := Prod.ext hc (Prod.ext heq hmq)
        exact hEq ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih (by simpa only [rowBits, hc, ite_false] using h))

def exceptionBits (corner : Fin 40320) : Nat :=
  rowBits corner (radius17Exceptions.map pairedOfLegacy)

def physicalBits : Nat := 2 ^ (20160 * 24) - 1

theorem physicalBits_marked (edge : Fin 20160) (middle : Fin 24) :
    physicalBits.testBit (bitIndex edge middle) = true := by
  have he := edge.isLt
  have hm := middle.isLt
  rw [physicalBits, bitIndex, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]

/-- Once a row is full, a face turn transports the entire row to the
next corner rank. This step needs only the corner permutation. -/
theorem RowSound.full_prepass {radius : Nat} {prior next : Fin 40320} {t : Turn}
    {ht : t ∈ phaseTwoMoves}
    (row : RowSound radius prior physicalBits)
    (source : (step (phaseTwoTurn t ht)⁻¹ (next, 0, 0)).1 = prior) :
    RowSound (radius + 1) next physicalBits := by
  intro g hc _
  let a := phaseTwoTurn t ht
  have hp : (PairedPhaseTwo.coords (a⁻¹ * g)).1 = prior := by
    rw [← step_correct]
    simpa only [step, hc] using source
  have hb := row (a⁻¹ * g) hp (physicalBits_marked _ _)
  have hw := cosetHit_prepass hb ht
  change CosetHit 1 (radius + 1) (a * (a⁻¹ * g)).val at hw
  rwa [mul_inv_cancel_left] at hw

def checkCompleteRow (corner : Fin 40320) (bits : Nat) : Bool :=
  ((bits ||| exceptionBits corner) &&& physicalBits) == physicalBits

theorem checkCompleteRow_sound {corner : Fin 40320} {bits : Nat}
    (row : RowSound 17 corner bits) (checked : checkCompleteRow corner bits = true)
    (g : preservedPhase) (hc : (PairedPhaseTwo.coords g).1 = corner) :
    SolvedBy 18 g.val := by
  let q := PairedPhaseTwo.coords g
  have h := congrArg (fun n : Nat => n.testBit (bitIndex q.2.1 q.2.2))
    (beq_iff_eq.mp checked)
  rw [Nat.testBit_and, physicalBits_marked, Bool.and_true, Nat.testBit_or] at h
  rcases Bool.or_eq_true_iff.mp h with hb | he
  · have hs : SolvedBy 17 g.val⁻¹ := by
      simpa only [one_mul] using (row g hc hb).2
    exact solvedBy_mono (by simpa only [inv_inv] using solvedBy_inverse hs) (by decide)
  · have hm := mem_of_rowBits he
    obtain ⟨a, ha, hq⟩ := List.mem_map.mp hm
    change pairedOfLegacy a = (corner, q.2.1, q.2.2) at hq
    have hh : a = CosetBitmap.rowCoords g := by
      apply pairedOfLegacy_injective
      rw [pairedOfLegacy_rowCoords, hq]
      exact Prod.ext hc.symm rfl
    exact WordCertificate.radius17Exceptions_solvedBy_eighteen (hh ▸ ha)

theorem phaseTwo_solvedBy_eighteen_of_rows (rows : Fin 40320 → Nat)
    (sound : ∀ c, RowSound 17 c (rows c))
    (complete : ∀ c, checkCompleteRow c (rows c) = true)
    (g : preservedPhase) : SolvedBy 18 g.val :=
  checkCompleteRow_sound (sound _) (complete _) g rfl

/-- The checked rows give the twenty-turn bound in every coset with a
phase-two entry of at most two turns. -/
theorem solvedBy_twenty_of_short_entry_rows (rows : Fin 40320 → Nat)
    (sound : ∀ c, RowSound 17 c (rows c))
    (complete : ∀ c, checkCompleteRow c (rows c) = true)
    (base g : cubeGroup) (entry : List Turn) (hlen : entry.length ≤ 2)
    (hphase : phaseOne g.val = phaseOne base.val)
    (hentry : phaseOne (eval action entry * base.val) = phaseOne 1) :
    SolvedBy 20 g.val := by
  let e : WordCertificate.PhaseEntry base 20 := {
    word := entry
    length_le := by omega
    enters := ⟨cubeGroup.mul_mem (word_mem_cubeGroup entry) base.property,
      phaseOne_solved_iff.mp hentry⟩
    region := Set.univ
    solves := fun p _ => solvedBy_mono (phaseTwo_solvedBy_eighteen_of_rows rows sound complete p)
      (by omega)
  }
  exact WordCertificate.solvedBy_of_phaseCover (entries := [e])
    (fun _ => ⟨e, List.mem_cons_self, Set.mem_univ _⟩) hphase

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
