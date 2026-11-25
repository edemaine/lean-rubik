module

public import Rubik.OddHTMRoutedPhaseComplete
public import Rubik.OddHTMKernelCosetPoints
public import Rubik.OddHTMTranslatedCosets
public import Rubik.OddHTMRoutedPhaseMoves
import Mathlib.Tactic

/-! Combine translated phase-two certificates and saved point solutions into a coset cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap
open PairedPhaseTwo (Coordinates coords_injective coords_bijective step step_correct)
open Network (routeIndex)

def CosetRowSound (base : PositionPerm) (budget : Nat) (c : Fin 40320) (bits : Nat) : Prop :=
  ∀ q : preservedPhase, (PairedPhaseTwo.coords q).1 = c →
    bits.testBit (bitIndex (PairedPhaseTwo.coords q).2.1 (PairedPhaseTwo.coords q).2.2) = true → CosetHit base budget (q⁻¹).val

theorem CosetRowSound.mono {base : PositionPerm} {r s bits : Nat} {c : Fin 40320}
    (h : CosetRowSound base r c bits) (hrs : r ≤ s) : CosetRowSound base s c bits := by
  intro q hc hb
  obtain ⟨hp, hw⟩ := h q hc hb
  exact ⟨hp, solvedBy_mono hw hrs⟩

theorem CosetRowSound.or {base : PositionPerm} {budget left right : Nat} {c : Fin 40320}
    (hl : CosetRowSound base budget c left) (hr : CosetRowSound base budget c right) :
    CosetRowSound base budget c (left ||| right) := by
  intro q hc hb
  rw [Nat.testBit_or] at hb
  exact (Bool.or_eq_true_iff.mp hb).elim (hl q hc) (hr q hc)

theorem CosetRowSound.singleton {base : PositionPerm} {budget : Nat} {q : preservedPhase}
    (h : CosetHit base budget (q⁻¹).val) : CosetRowSound base budget (PairedPhaseTwo.coords q).1
      (2 ^ bitIndex (PairedPhaseTwo.coords q).2.1 (PairedPhaseTwo.coords q).2.2) := by
  intro a hc ha
  rw [Nat.testBit_two_pow] at ha
  have he := of_decide_eq_true ha
  unfold bitIndex at he
  have l := (PairedPhaseTwo.coords a).2.1.isLt
  have r := (PairedPhaseTwo.coords q).2.1.isLt
  have eq : a = q := coords_injective
    (Prod.ext hc (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  exact eq.symm ▸ h

theorem CosetRowSound.checkedPoint {budget baseLen baseCode wordLen wordCode : Nat}
    {q : preservedPhase}
    (h : WordCertificate.checkCosetPoint budget baseLen baseCode wordLen wordCode (rowCoords q⁻¹) = true) :
    CosetRowSound (eval action ((WordCertificate.decodeWord baseLen baseCode).map WordCertificate.turnAt))
      budget (PairedPhaseTwo.coords q).1 (2 ^ bitIndex (PairedPhaseTwo.coords q).2.1 (PairedPhaseTwo.coords q).2.2) :=
  CosetRowSound.singleton (WordCertificate.checkCosetPoint_sound h q⁻¹ rfl)

theorem RowSound.translated {base : PositionPerm} {depth radius bits : Nat}
    {c : Fin 40320} {pull : RowPull} {a : preservedPhase}
    (entry : CosetHit base depth a.val) (valid : pull.Valid a)
    (row : RowSound radius (pull.corner c) bits) :
    CosetRowSound base (depth + radius) c (pull.apply bits) := by
  intro q hc hb
  have hstep := step_correct a q
  have hcorner : (PairedPhaseTwo.coords (a * q)).1 = pull.corner c := by
    rw [← hstep, ← valid.corner, hc]
  rw [RowPull.apply_testBit valid, hstep] at hb
  apply cosetHit_of_translated_ball (g := q⁻¹) entry
  simpa only [inv_inv] using row (a * q) hcorner hb

/-- A translated full row only needs the corner action of the entry. -/
theorem RowSound.translated_full {base : PositionPerm} {depth radius : Nat}
    {c : Fin 40320} {a : preservedPhase} (entry : CosetHit base depth a.val)
    (row : RowSound radius (step a (c, 0, 0)).1 physicalBits) :
    CosetRowSound base (depth + radius) c physicalBits := by
  intro q corner _
  have hcorner : (PairedPhaseTwo.coords (a * q)).1 = (step a (c, 0, 0)).1 := by
    rw [← step_correct]
    simp only [step, corner]
    rfl
  apply cosetHit_of_translated_ball (g := q⁻¹) entry
  simpa only [inv_inv] using row (a * q) hcorner (physicalBits_marked _ _)

def RowPull.identity : RowPull := ⟨id, [], id⟩

def RowPull.comp (a b : RowPull) : RowPull :=
  ⟨a.corner ∘ b.corner, a.edge ++ b.edge, a.middle ∘ b.middle⟩

private theorem step_identity (q : Coordinates) : step 1 q = q := by
  obtain ⟨x, rfl⟩ := coords_bijective.2 q
  rw [step_correct, one_mul]

private theorem step_product (a b : preservedPhase) (q : Coordinates) : step a (step b q) = step (a * b) q := by
  obtain ⟨x, rfl⟩ := coords_bijective.2 q
  rw [step_correct b x, step_correct a (b * x), step_correct (a * b) x, mul_assoc]

theorem RowPull.identity_valid : RowPull.identity.Valid (1 : preservedPhase) := by
  constructor
  · intro _ h
    cases h
  · intro _ h
    cases h
  · intro q
    rw [step_identity]
    rfl
  · intro q
    rw [step_identity]
    rfl
  · intro q
    rw [step_identity]
    rfl

theorem RowPull.Valid.comp {pa pb : RowPull} {a b : preservedPhase}
    (ha : pa.Valid a) (hb : pb.Valid b) : (pa.comp pb).Valid (a * b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact (List.mem_append.mp hs).elim (ha.stages _) (hb.stages _)
  · intro s hs
    exact (List.mem_append.mp hs).elim (ha.bounds _) (hb.bounds _)
  · intro q
    change pa.corner (pb.corner q.1) = _
    rw [hb.corner q, ha.corner (step b q), step_product]
  · intro q
    change routeIndex (pa.edge ++ pb.edge) q.2.1.val = _
    have he : routeIndex (pa.edge ++ pb.edge) q.2.1.val =
        routeIndex pa.edge (routeIndex pb.edge q.2.1.val) := by simp only [routeIndex, List.foldr_append]
    rw [he, hb.edge q, ha.edge (step b q), step_product]
  · intro q
    change pa.middle (pb.middle q.2.2) = _
    rw [hb.middle q, ha.middle (step b q), step_product]

def RowPull.ofMoves : List (Fin 10) → RowPull
  | [] => .identity
  | t :: ts => recordedMoves[t.val].pull.comp (RowPull.ofMoves ts)

/-- A word in the verified phase-two moves supplies the translation for its product. -/
theorem RowPull.ofMoves_valid (w : List (Fin 10)) :
    (RowPull.ofMoves w).Valid (w.map recordedInverse).prod := by
  induction w with
  | nil => exact RowPull.identity_valid
  | cons t ts ih => exact (recordedPulls_valid t).comp ih

/-- An entry and a phase-two row provide a solution wherever their translated bitmap is set. -/
def TranslatedRowSound (base : PositionPerm) (budget : Nat) (c : Fin 40320) (source : RowPull × Nat) : Prop :=
  ∃ (a : preservedPhase) (d r : Nat), CosetHit base d a.val ∧ source.1.Valid a ∧
    RowSound r (source.1.corner c) source.2 ∧ d + r ≤ budget

def checkCosetRow (points : Nat) (sources : List (RowPull × Nat)) : Bool :=
  (physicalBits &&& gather points sources) == physicalBits

theorem checkCosetRow_sound {base : PositionPerm} {budget points : Nat} {c : Fin 40320}
    {sources : List (RowPull × Nat)} (marked : CosetRowSound base budget c points)
    (translated : ∀ s ∈ sources, TranslatedRowSound base budget c s)
    (checked : checkCosetRow points sources = true)
    (q : preservedPhase) (hc : (PairedPhaseTwo.coords q).1 = c) : CosetHit base budget (q⁻¹).val := by
  have all : CosetRowSound base budget c (gather points sources) := by
    unfold gather
    apply List.foldlRecOn (motive := CosetRowSound base budget c)
    · exact marked
    · intro row previous s hs
      obtain ⟨a, d, r, entry, valid, sound, fit⟩ := translated s hs
      exact previous.or ((sound.translated entry valid).mono fit)
  have he := congrArg (fun n : Nat => n.testBit (bitIndex (PairedPhaseTwo.coords q).2.1 (PairedPhaseTwo.coords q).2.2))
    (beq_iff_eq.mp checked)
  rw [Nat.testBit_and, physicalBits_marked, Bool.true_and] at he
  exact all q hc he

theorem solvedBy_of_coset_rows (base : cubeGroup) {budget : Nat}
    (covered : ∀ c (q : preservedPhase), (PairedPhaseTwo.coords q).1 = c → CosetHit base.val budget (q⁻¹).val)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne base.val) : SolvedBy budget g := by
  apply solvedBy_of_coset_coverage base _ hg hphase
  intro a
  simpa only [inv_inv] using covered _ a⁻¹ rfl

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
