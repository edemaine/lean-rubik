module

public import Rubik.OddHTMCoset
public meta import Rubik.OddHTMCoset
import Mathlib.Tactic

/-! A depth-limited coset search with a certified pruning bound and prepass. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

abbrev PhaseKey := List (Option Axis)

/-- The estimate may depend on the quotient position. For an exact-depth
search, it may never exceed the length of a word that reaches phase two. -/
def Admissible (estimate : PhaseKey → ℕ) : Prop :=
  ∀ (p : PositionPerm) (w : List Turn), eval action w * p ∈ phaseStabilizer →
    estimate (phaseOne p) ≤ w.length

theorem zero_admissible : Admissible (fun _ => 0) := fun _ _ _ => Nat.zero_le _

def search (estimate : PhaseKey → ℕ) :
    ℕ → Option Turn → PositionPerm → List PositionPerm
  | 0, _, p =>
    if phaseOne p = phaseOne 1 then [p] else []
  | n + 1, previous, p =>
    if estimate (phaseOne p) ≤ n + 1 then
      (turns.filter fun t => previous.all fun prev => decide (Next prev t)).flatMap fun t =>
        search estimate n (some t) (action t * p)
    else []

/-- Every emitted hit is genuine for any pruning function. Admissibility is
needed only to show that no hits are skipped. -/
theorem search_sound (estimate : PhaseKey → ℕ) (n : ℕ) (previous : Option Turn)
    (p h : PositionPerm) (hm : h ∈ search estimate n previous p) :
    h ∈ phaseStabilizer ∧ ∃ w ∈ continuations n previous, eval action w * p = h := by
  induction n generalizing previous p with
  | zero =>
    by_cases hp : phaseOne p = phaseOne 1
    · simp only [search, hp, ite_true, List.mem_singleton] at hm
      subst h
      exact ⟨phaseOne_solved_iff.mp hp, [], by simp [continuations], by simp⟩
    · simp [search, hp] at hm
  | succ n ih =>
    by_cases hp : estimate (phaseOne p) ≤ n + 1
    · simp only [search, hp, ite_true, List.mem_flatMap] at hm
      obtain ⟨t, ht, hr⟩ := hm
      obtain ⟨hh, v, hv, he⟩ := ih (some t) (action t * p) hr
      refine ⟨hh, t :: v, ?_, by simpa only [eval_cons, mul_assoc] using he⟩
      simp only [continuations, List.mem_flatMap, List.mem_map]
      exact ⟨t, ht, v, hv, rfl⟩
    · simp [search, hp] at hm

theorem mem_search {estimate : PhaseKey → ℕ} (hadm : Admissible estimate)
    (n : ℕ) (previous : Option Turn) (p h : PositionPerm) :
    h ∈ search estimate n previous p ↔
      h ∈ phaseStabilizer ∧ ∃ w ∈ continuations n previous, eval action w * p = h := by
  refine ⟨search_sound estimate n previous p h, ?_⟩
  induction n generalizing previous p with
  | zero =>
    simp only [continuations, List.mem_singleton, exists_eq_left, eval_nil, one_mul]
    rintro ⟨hh, rfl⟩
    simp [search, phaseOne_solved_iff.mpr hh]
  | succ n ih =>
    rintro ⟨hh, w, hw, he⟩
    have hn := ((mem_continuations _ _ _).mp hw).1
    have hp : estimate (phaseOne p) ≤ n + 1 := by
      rw [← hn]
      exact hadm p w (he.symm ▸ hh)
    simp only [search, hp, ite_true, List.mem_flatMap]
    simp only [continuations, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨t, ht, v, hv, rfl⟩ := hw
    exact ⟨t, ht, ih (some t) (action t * p)
      ⟨hh, v, hv, by simpa only [eval_cons, mul_assoc] using he⟩⟩

/-- Merge a search through depth `k` with already marked positions by applying
all allowed phase-two moves to the old marks. -/
def prepass (hits : List PositionPerm) : List PositionPerm :=
  hits ++ hits.flatMap fun h => phaseTwoMoves.map (fun t => action t * h)

theorem prepass_sound {p : PositionPerm} {k : ℕ} {hits : List PositionPerm}
    (hh : ∀ h ∈ hits, CosetHit p k h) (h : PositionPerm) (hm : h ∈ prepass hits) :
    CosetHit p (k + 1) h := by
  simp only [prepass, List.mem_append, List.mem_flatMap, List.mem_map] at hm
  rcases hm with hm | ⟨prev, hprev, t, ht, rfl⟩
  · exact ⟨(hh h hm).1, solvedBy_mono (hh h hm).2 (Nat.le_succ _)⟩
  · exact cosetHit_prepass (hh prev hprev) ht

/-- A full canonical search through the move budget. The prepass lets the
checker cover some deeper positions without visiting each solution word. -/
def searchThrough (estimate : PhaseKey → ℕ) (k : ℕ) (p : PositionPerm) :
    List PositionPerm :=
  (List.range (k + 1)).flatMap fun n => search estimate n none p

theorem mem_searchThrough {estimate : PhaseKey → ℕ} (hadm : Admissible estimate)
    (p h : PositionPerm) (k : ℕ) :
    h ∈ searchThrough estimate k p ↔ CosetHit p k h := by
  simp only [searchThrough, List.mem_flatMap, List.mem_range, cosetHit_iff]
  constructor
  · rintro ⟨n, hn, hm⟩
    obtain ⟨hh, w, hw, he⟩ := (mem_search hadm n none p h).mp hm
    exact ⟨hh, w, ((mem_continuations _ _ _).mp hw).1.le.trans (Nat.le_of_lt_succ hn), he⟩
  · rintro ⟨hh, w, hw, he⟩
    obtain ⟨n, hn, v, hv, hv'⟩ := canonical_search_complete w hw
    exact ⟨n, Nat.lt_succ_of_le hn, (mem_search hadm n none p h).mpr ⟨hh, v, hv, hv' ▸ he⟩⟩

set_option maxRecDepth 4096 in
theorem solved_coset_one_turn :
    (search (fun _ => 0) 1 none (1 : PositionPerm)).length = 10 := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem right_turn_coset_one_turn :
    (search (fun _ => 0) 1 none (action ((.x, true), .positive))).length = 2 := by
  decide +kernel

end Rubik.Cube.Odd.HTM
