module

public import Rubik.OddHTMCompactPhase
public meta import Rubik.OddHTMCompactPhase
import Mathlib.Tactic

/-! Exhaust a fixed entry depth with cached edge tables and parallel checks
of the first-turn branches. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

namespace EntryCensus

structure Move where
  edge : PhaseEdgeMove
  corner : Vector (CornerIndex × CornerTwist) 8

def Move.ofTurn (t : Turn) : Move :=
  ⟨phaseEdgeMove t, (phaseJobMove t).cornerPull⟩

def Move.step (move : Move) (p : CompactPhase) : CompactPhase :=
  ⟨move.edge.step p.edges, Vector.ofFn fun i =>
    let (src, twist) := move.corner[i.val]
    twist + p.corners[src.val]⟩

theorem Move.step_eq (t : Turn) (p : CompactPhase) :
    (ofTurn t).step p = (phaseJobMove t).step p := by
  simp only [step, ofTurn, PhaseJobMove.step, phaseJobMove_stepEdges]

theorem Move.step_append (t : Turn) (w : List Turn) :
    (ofTurn t).step (compactPhase w) = compactPhase (w ++ [t]) := by
  simp only [compactPhase, List.foldl_append, List.foldl_cons, List.foldl_nil,
    cachedPhaseJobMove_eq, step_eq]

def moves : List (Turn × Move) := turns.map fun t => (t, Move.ofTurn t)

def permitted (previous : Option Turn) : List (Turn × Move) :=
  moves.filter fun entry => previous.all fun t => decide (Next t entry.1)

theorem permitted_eq (previous : Option Turn) :
    permitted previous = (turns.filter fun t => previous.all fun p => decide (Next p t)).map
      (fun t => (t, Move.ofTurn t)) := by
  simp only [permitted, moves, List.filter_map, Function.comp_def]

def checkFrom (accept : CompactPhase → Bool) : ℕ → Option Turn → CompactPhase → Bool
  | 0, _, p => accept p
  | n + 1, previous, p =>
    (permitted previous).all fun entry =>
      checkFrom accept n (some entry.1) (entry.2.step p)

theorem checkFrom_eq (accept : CompactPhase → Bool) (n : ℕ) (previous : Option Turn)
    (w : List Turn) :
    checkFrom accept n previous (compactPhase w) =
      (continuations n previous).all (fun tail => accept (compactPhase (w ++ tail))) := by
  induction n generalizing previous w with
  | zero => simp [checkFrom, continuations]
  | succ n ih =>
    simp only [checkFrom, permitted_eq, List.all_map, continuations, List.all_flatMap]
    congr 1
    funext t
    change checkFrom accept n (some t) ((Move.ofTurn t).step (compactPhase w)) = _
    rw [Move.step_append, ih]
    simp only [List.append_assoc, List.singleton_append, Function.comp_def]

def checkAt (accept : CompactPhase → Bool) : ℕ → Bool
  | 0 => accept (compactPhase [])
  | n + 1 =>
    ((permitted none).map fun (t, move) =>
      Task.spawn fun () => checkFrom accept n (some t) (move.step (compactPhase []))).all Task.get

theorem checkAt_eq (accept : CompactPhase → Bool) (n : ℕ) :
    checkAt accept n = (continuations n none).all (fun w => accept (compactPhase w)) := by
  have h : checkAt accept n = checkFrom accept n none (compactPhase []) := by
    cases n <;> simp [checkAt, checkFrom, Task.spawn, Function.comp_def]
  rw [h, checkFrom_eq]
  simp only [List.nil_append]

theorem checkAt_sound {accept : CompactPhase → Bool} {n : ℕ} (h : checkAt accept n = true)
    {w : List Turn} (hw : w ∈ continuations n none) : accept (compactPhase w) = true := by
  rw [checkAt_eq] at h
  exact List.all_eq_true.mp h w hw

/-- Every entry gives a canonical word of no greater length in the same coset. -/
theorem canonical_of_entry (w entry : List Turn)
    (he : phaseOne (eval action entry * eval action w) = phaseOne 1) :
    ∃ n ≤ entry.length, ∃ u ∈ continuations n none, jobKey w = jobKey u := by
  have hlen : (undo inverseTurn entry).length ≤ entry.length := (undo_length _ _).le
  obtain ⟨n, hn, u, hu, heu⟩ := canonical_search_complete (undo inverseTurn entry) hlen
  have hp : phaseOne (eval action w) = phaseOne (eval action u) := by
    apply phaseOne_eq_iff.mpr
    rw [heu, eval_undo action inverseTurn inverseTurn_action, inv_inv]
    exact phaseOne_solved_iff.mp he
  exact ⟨n, hn, u, hu, by simpa only [decodeJobKey_word] using congrArg decodeJobKey hp⟩

end EntryCensus
end Rubik.Cube.Odd.HTM
