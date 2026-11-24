module

public import Rubik.OddHTMSearch
import Mathlib.Tactic

/-! Admissible phase-one bounds can be checked on a smaller pattern graph. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def phaseStep (t : Turn) (key : PhaseKey) : PhaseKey :=
  referenceStickers.map fun s => key[referenceStickers.idxOf ((action t).symm s)]?.getD none

theorem phaseStep_effect (t : Turn) (p : PositionPerm) :
    phaseStep t (phaseOne p) = phaseOne (action t * p) := by
  unfold phaseStep phaseOne
  apply List.map_congr_left
  intro s _
  let a := (action t).symm s
  have ha : referenceStickers.idxOf a < referenceStickers.length :=
    List.idxOf_lt_length_of_mem (mem_referenceStickers a)
  change ((referenceStickers.map fun s => phaseLabel (p.symm s))[referenceStickers.idxOf a]?).getD none =
    phaseLabel (p.symm a)
  simp only [List.getElem?_map, List.getElem?_eq_getElem ha, Option.map_some, Option.getD_some,
    List.getElem_idxOf]

/-- A proposed lower bound is admissible if it is zero at the goal and can
decrease by at most one along each labelled edge. -/
theorem admissible_of_step {estimate : PhaseKey → ℕ}
    (hzero : estimate (phaseOne 1) = 0)
    (hstep : ∀ t : Turn, ∀ key : PhaseKey, estimate key ≤ estimate (phaseStep t key) + 1) :
    Admissible estimate := by
  intro p w
  induction w generalizing p with
  | nil =>
    intro hp
    rw [eval_nil, one_mul] at hp
    rw [phaseOne_solved_iff.mpr hp, hzero]
    rfl
  | cons t w ih =>
    intro hp
    have he : eval action w * (action t * p) ∈ phaseStabilizer := by
      simpa only [eval_cons, mul_assoc] using hp
    exact (hstep t (phaseOne p)).trans (by rw [phaseStep_effect]; exact Nat.succ_le_succ (ih _ he))

/-- A projection may retain just the coordinates used by a pattern database.
Its successor must be determined by the projected key alone. -/
structure Pattern (K : Type) where
  key : PhaseKey → K
  step : Turn → K → K
  step_eq : ∀ t p, key (phaseStep t p) = step t (key p)

theorem Pattern.admissible {K : Type} (pattern : Pattern K) {distance : K → ℕ}
    (hzero : distance (pattern.key (phaseOne 1)) = 0)
    (hstep : ∀ t : Turn, ∀ key : K, distance key ≤ distance (pattern.step t key) + 1) :
    Admissible (fun p => distance (pattern.key p)) := by
  apply admissible_of_step hzero
  intro t k
  rw [pattern.step_eq]
  apply hstep

namespace Pattern

variable {K : Type} [BEq K] [LawfulBEq K]

def lookup (entries : List (K × ℕ)) (key : K) : ℕ :=
  ((entries.find? fun entry => entry.1 == key).map Prod.snd).getD 0

def check (pattern : Pattern K) (entries : List (K × ℕ)) : Bool :=
  (lookup entries (pattern.key (phaseOne 1)) == 0) &&
  entries.all (fun e => turns.all (fun t =>
    decide (e.2 ≤ lookup entries (pattern.step t e.1) + 1)))

theorem check_admissible (pattern : Pattern K) (entries : List (K × ℕ))
    (h : check pattern entries = true) : Admissible (fun p => lookup entries (pattern.key p)) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  apply pattern.admissible h.1
  intro t k
  unfold lookup
  cases hk : entries.find? (fun entry => entry.1 == k) with
  | none => exact Nat.zero_le _
  | some e =>
    have hf := List.find?_some hk
    have he : e.1 = k := beq_iff_eq.mp hf
    have hm := List.mem_of_find?_eq_some hk
    have hstep := h.2 e hm t (mem_turns t)
    rw [he] at hstep
    exact hstep

end Pattern
end Rubik.Cube.Odd.HTM
