module

public import Rubik.OddHTM
public meta import Rubik.OddHTM
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-! Relabeling and certified coverage rules for the 3×3 coset search. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def inverseTurn (t : Turn) : Turn := (t.1, (Odd.inverse (turn t)).2.2)

/-- A position is within the budget if an outer-turn word returns its full
sticker permutation to the identity. -/
def SolvedBy (k : ℕ) (p : PositionPerm) : Prop :=
  ∃ w : List Turn, w.length ≤ k ∧ eval action w * p = 1

theorem solvedBy_mono {k l : ℕ} {p : PositionPerm} (h : SolvedBy k p) (hle : k ≤ l) :
    SolvedBy l p := by
  obtain ⟨w, hw, hsol⟩ := h
  exact ⟨w, hw.trans hle, hsol⟩

theorem outerDiameter_of_word_bound {k : ℕ}
    (h : ∀ w : List Turn, SolvedBy k (eval action w)) : OuterDiameterLE k := by
  intro w hw
  obtain ⟨w', rfl⟩ := outerWord_lift w hw
  obtain ⟨u, hul, hu⟩ := h w'
  refine ⟨u.map turn, by simpa using hul, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    exact turn_outer a
  · funext s
    unfold execute
    rw [eval_turn, eval_turn]
    have he : (eval action w').symm ((eval action u).symm s) = s := by
      have hf := congrArg (fun p : PositionPerm => p.symm s) hu
      exact hf
    exact congrArg solved he

/-- Ignore signs on faces, and erase the side-facing stickers of cubies in
the upper and lower layers. This is the phase-one relabeling. -/
def phaseLabel (s : Sticker 0) : Option Axis :=
  if coordinate .y s.val.1 = none ∨ s.val.2.1 = .y then some s.val.2.1 else none

def phaseOne (p : PositionPerm) : List (Option Axis) :=
  referenceStickers.map fun s => phaseLabel (p.symm s)

def phaseStabilizer : Subgroup PositionPerm where
  carrier := {p | ∀ s, phaseLabel (p s) = phaseLabel s}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb s => (ha (b s)).trans (hb s)
  inv_mem' := fun {a} ha s => by
    have h := ha (a.symm s)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

theorem phaseOne_eq_iff {p q : PositionPerm} :
    phaseOne p = phaseOne q ↔ q⁻¹ * p ∈ phaseStabilizer := by
  constructor
  · intro h s
    have hm := mem_referenceStickers (p s)
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    have hv := congrArg (fun list : List (Option Axis) => list[i]?) h
    simp only [phaseOne, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      he, Option.some.injEq, Equiv.symm_apply_apply] at hv
    exact hv.symm
  · intro h
    unfold phaseOne
    apply List.map_congr_left
    intro s _
    have hh := h (p.symm s)
    change phaseLabel (q.symm (p (p.symm s))) = phaseLabel (p.symm s) at hh
    rw [Equiv.apply_symm_apply] at hh
    exact hh.symm

theorem phaseOne_solved_iff {p : PositionPerm} :
    phaseOne p = phaseOne 1 ↔ p ∈ phaseStabilizer := by
  rw [phaseOne_eq_iff, inv_one, one_mul]

/-- The ten phase-two moves, consisting of any U/D turn or a side half turn. -/
def phaseTwoMoves : List Turn :=
  turns.filter fun t => t.1.1 == Axis.y || t.2 == Angle.half

theorem phaseTwoMoves_length : phaseTwoMoves.length = 10 := by decide

private def phaseTwoCheck : Bool :=
  phaseTwoMoves.all fun t => phaseOne (action t) == phaseOne 1

set_option maxRecDepth 4096 in
private theorem phaseTwoCheck_correct : phaseTwoCheck = true := by decide +kernel

theorem phaseTwo_preserves {t : Turn} (ht : t ∈ phaseTwoMoves) :
    action t ∈ phaseStabilizer :=
  phaseOne_solved_iff.mp (beq_iff_eq.mp (List.all_eq_true.mp phaseTwoCheck_correct t ht))

/-- Words that take the representative into the phase-one stabilizer give
one solved position in its coset. The stabilizer element is the bitmap key. -/
def CosetHit (p : PositionPerm) (k : ℕ) (h : PositionPerm) : Prop :=
  h ∈ phaseStabilizer ∧ SolvedBy k (p * h⁻¹)

theorem cosetHit_iff {p h : PositionPerm} {k : ℕ} :
    CosetHit p k h ↔ h ∈ phaseStabilizer ∧
      ∃ w : List Turn, w.length ≤ k ∧ eval action w * p = h := by
  unfold CosetHit SolvedBy
  constructor
  · rintro ⟨hh, w, hw, hsol⟩
    refine ⟨hh, w, hw, ?_⟩
    have he := congrArg (fun r : PositionPerm => r * h) hsol
    simpa only [one_mul, mul_assoc, inv_mul_cancel, mul_one] using he
  · rintro ⟨hh, w, hw, hsol⟩
    exact ⟨hh, w, hw, by rw [← mul_assoc, hsol, mul_inv_cancel]⟩

theorem cosetHit_of_word (p : PositionPerm) (w : List Turn)
    (h : phaseOne (eval action w * p) = phaseOne 1) :
    CosetHit p w.length (eval action w * p) :=
  cosetHit_iff.mpr ⟨phaseOne_solved_iff.mp h, w, le_rfl, rfl⟩

/-- A bitmap prepass can mark the image of a hit under any phase-two move
while charging one additional turn. -/
theorem cosetHit_prepass {p h : PositionPerm} {k : ℕ}
    (hh : CosetHit p k h) {t : Turn} (ht : t ∈ phaseTwoMoves) :
    CosetHit p (k + 1) (action t * h) := by
  obtain ⟨hm, w, hw, hsol⟩ := cosetHit_iff.mp hh
  refine cosetHit_iff.mpr ⟨phaseStabilizer.mul_mem (phaseTwo_preserves ht) hm,
    w ++ [t], by simpa using Nat.succ_le_succ hw, ?_⟩
  rw [eval_append, eval_singleton, mul_assoc, hsol]

/-- Every reachable position is solved once its coset is covered by hits.
The checked hit is indexed in the same coordinates as the bitmap. -/
theorem outerDiameter_of_coset_hits {k : ℕ}
    (h : ∀ w : List Turn, ∃ p : PositionPerm,
      phaseOne (eval action w) = phaseOne p ∧ CosetHit p k ((eval action w)⁻¹ * p)) :
    OuterDiameterLE k := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨p, _, _, hh⟩ := h w
  have he : p * ((eval action w)⁻¹ * p)⁻¹ = eval action w := by group
  exact he ▸ hh

end Rubik.Cube.Odd.HTM
