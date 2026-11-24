module

public import Rubik.OddHTMKernelPhaseIndex

/-! Reduce a coset cover to a cover of the three independent phase-two coordinates. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

/-- A word entering phase two and a region that can be solved with its remaining budget. -/
structure PhaseEntry (base : cubeGroup) (budget : Nat) where
  word : List Turn
  length_le : word.length ≤ budget
  enters : eval action word * base.val ∈ preservedPhase
  region : Set DensePhaseTwo
  solves : ∀ p : preservedPhase, denseCoordinates p ∈ region →
    SolvedBy (budget - word.length) p.val

def PhaseEntry.covers {base : cubeGroup} {budget : Nat}
    (e : PhaseEntry base budget) (c : DensePhaseTwo) : Prop :=
  denseStep ⟨eval action e.word * base.val, e.enters⟩ c ∈ e.region

theorem PhaseEntry.solvedBy {base : cubeGroup} {budget : Nat} (e : PhaseEntry base budget)
    (p : preservedPhase) (h : e.covers (denseCoordinates p)) :
    SolvedBy budget (base.val * p.val) := by
  let a : preservedPhase := ⟨eval action e.word * base.val, e.enters⟩
  change denseStep a (denseCoordinates p) ∈ e.region at h
  rw [denseStep_correct] at h
  obtain ⟨u, hlen, hsol⟩ := e.solves (a * p) h
  refine ⟨e.word ++ u, ?_, ?_⟩
  · rw [List.length_append]
    exact (Nat.add_le_add_left hlen _).trans_eq (Nat.add_sub_of_le e.length_le)
  · change eval action u * ((eval action e.word * base.val) * p.val) = 1 at hsol
    rw [eval_append, mul_assoc, ← mul_assoc (eval action e.word), hsol]

theorem solvedBy_of_phaseCover {base : cubeGroup} {budget : Nat}
    {entries : List (PhaseEntry base budget)}
    (cover : ∀ c : DensePhaseTwo, ∃ e ∈ entries, e.covers c)
    {p : cubeGroup} (hp : phaseOne p.val = phaseOne base.val) : SolvedBy budget p.val := by
  let a : preservedPhase := ⟨base.val⁻¹ * p.val,
    phaseTwo_le_preservedPhase ((phaseOne_eq_iff_phaseTwo p.property base.property).mp hp)⟩
  obtain ⟨e, _, hc⟩ := cover (denseCoordinates a)
  have h := e.solvedBy a hc
  change SolvedBy budget (base.val * (base.val⁻¹ * p.val)) at h
  rwa [mul_inv_cancel_left] at h

end Rubik.Cube.Odd.HTM.WordCertificate
