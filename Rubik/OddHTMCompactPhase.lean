module

public import Rubik.OddHTMEdgeDistances
import Mathlib.Tactic

/-! Apply cached moves to the compact phase-one coordinates. Traversing
short words no longer reapplies sticker geometry for every job key. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

structure CompactPhase where
  edges : CoverKey
  corners : Vector CornerTwist 8

def CompactPhase.ofWord (word : List Turn) : CompactPhase :=
  ⟨(wordEdgePattern word).coverKey, Vector.ofFn (cornerOccupants word).twist⟩

def CompactPhase.index (p : CompactPhase) : JobIndex :=
  jobIndex (p.edges, fun i => p.corners[i.val])

theorem CompactPhase.ofWord_index (w : List Turn) :
    (CompactPhase.ofWord w).index = jobIndex (jobKey w) := by
  simp only [CompactPhase.index, CompactPhase.ofWord, Vector.getElem_ofFn,
    jobKey]
  rfl

structure PhaseJobMove where
  edgePull : Vector EdgeIndex 12
  edgeFlip : EdgeMask
  cornerPull : Vector (CornerIndex × CornerTwist) 8

def phaseJobMove (t : Turn) : PhaseJobMove :=
  let edge := generatorEdgeAction (inverseTurn t)
  let corner := generatorCornerAction (inverseTurn t)
  ⟨Vector.ofFn edge.piece, Network.pack fun i => orientationBit (edge.flip i),
    Vector.ofFn fun i => (corner.piece i, corner.twist i)⟩

def PhaseJobMove.stepEdges (move : PhaseJobMove) (k : CoverKey) : CoverKey :=
  let pull := fun i : EdgeIndex => move.edgePull[i.val]
  (shuffleMask pull k.1, shuffleMask pull k.2 ^^^ move.edgeFlip)

theorem phaseJobMove_stepEdges (t : Turn) (k : CoverKey) :
    (phaseJobMove t).stepEdges k = (phaseEdgeMove t).step k := by
  simp only [PhaseJobMove.stepEdges, phaseJobMove, phaseEdgeMove, PhaseEdgeMove.step,
    maskLookup_table, Vector.getElem_ofFn, Fin.eta]

def PhaseJobMove.step (move : PhaseJobMove) (p : CompactPhase) : CompactPhase :=
  ⟨move.stepEdges p.edges, Vector.ofFn fun i =>
    let (src, twist) := move.cornerPull[i.val]
    twist + p.corners[src.val]⟩

theorem cornerOccupants_append_turn (w : List Turn) (t : Turn) :
    cornerOccupants (w ++ [t]) = (cornerOccupants w).comp (generatorCornerAction (inverseTurn t)) := by
  simp only [cornerOccupants, undo, List.reverse_append, List.reverse_singleton,
    List.map_cons, List.singleton_append, wordCornerAction]

theorem phaseJobMove_word (w : List Turn) (t : Turn) :
    (phaseJobMove t).step (CompactPhase.ofWord w) = CompactPhase.ofWord (w ++ [t]) := by
  simp only [PhaseJobMove.step, CompactPhase.ofWord, phaseJobMove_stepEdges, phaseEdgeMove_word]
  simp only [phaseJobMove, cornerOccupants_append_turn, Vector.getElem_ofFn, Fin.eta,
    CornerAction.comp]

def phaseJobMoves : List (Turn × PhaseJobMove) := turns.map fun t => (t, phaseJobMove t)

def cachedPhaseJobMove (t : Turn) : PhaseJobMove :=
  match phaseJobMoves.find? (fun a => a.1 == t) with
  | none => phaseJobMove t
  | some entry => entry.2

theorem cachedPhaseJobMove_eq (t : Turn) : cachedPhaseJobMove t = phaseJobMove t := by
  unfold cachedPhaseJobMove
  split
  · rfl
  · rename_i pair hp
    have htest : ((fun a : Turn × PhaseJobMove => a.1 == t) pair) = true :=
      List.find?_some (p := fun a : Turn × PhaseJobMove => a.1 == t) (a := pair) hp
    have ht : pair.1 = t := beq_iff_eq.mp htest
    have hm := List.mem_of_find?_eq_some hp
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
    exact congrArg phaseJobMove ht

def compactPhase (word : List Turn) : CompactPhase :=
  word.foldl (fun p t => (cachedPhaseJobMove t).step p) (CompactPhase.ofWord [])

theorem compactPhase_correct (w : List Turn) : compactPhase w = CompactPhase.ofWord w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w t ih =>
    simp only [compactPhase, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, cachedPhaseJobMove_eq, phaseJobMove_word]

theorem compactPhase_index (w : List Turn) :
    (compactPhase w).index = jobIndex (jobKey w) := by
  rw [compactPhase_correct, CompactPhase.ofWord_index]

/-- Enumerate canonical continuations while sharing the compact state of
each prefix. The reversed prefix supports constant-time extension. -/
def foldCompactWords {A : Type} (emit : A → List Turn → CompactPhase → A) :
    Nat → Option Turn → List Turn → CompactPhase → A → A
  | 0, _, rev, p, acc => emit acc rev.reverse p
  | n + 1, previous, rev, p, acc =>
    (turns.filter fun t => previous.all fun prev => decide (Next prev t)).foldl
      (fun a t => foldCompactWords emit n (some t) (t :: rev) ((cachedPhaseJobMove t).step p) a)
      acc

theorem foldCompactWords_eq {A : Type} (emit : A → List Turn → CompactPhase → A)
    (n : Nat) (previous : Option Turn) (rev : List Turn) (acc : A) :
    foldCompactWords emit n previous rev (compactPhase rev.reverse) acc =
      (continuations n previous).foldl
        (fun a tail => let w := rev.reverse ++ tail; emit a w (compactPhase w)) acc := by
  induction n generalizing previous rev acc with
  | zero => simp only [foldCompactWords, continuations, List.foldl_cons, List.foldl_nil, List.append_nil]
  | succ n ih =>
    simp only [foldCompactWords, continuations, List.foldl_flatMap, List.foldl_map]
    congr 1
    funext a t
    have hstep : (cachedPhaseJobMove t).step (compactPhase rev.reverse) =
        compactPhase (t :: rev).reverse := by
      rw [List.reverse_cons]
      simp only [compactPhase, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

end Rubik.Cube.Odd.HTM
