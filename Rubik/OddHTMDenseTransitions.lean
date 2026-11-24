module

public import Rubik.OddHTMDensePhaseTwo
import Mathlib.Tactic

/-! Tabulate the phase-two move action on the three independent parts of a
bitmap index. The tables have 40,320, 40,320, and 12 entries per move. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def phaseTwoTurn (t : Turn) (ht : t ∈ phaseTwoMoves) : preservedPhase :=
  ⟨action t, phaseTwo_le_preservedPhase (Subgroup.subset_closure (List.mem_map_of_mem ht))⟩

def cornerRankEquiv : Equiv.Perm (Mark 3 .y) ≃ Fin 40320 :=
  phaseCornerIndex.permCongr.trans (permIndex 8)

def edgeRankEquiv : Equiv.Perm (Mark 2 .y) ≃ Fin 40320 :=
  phaseEdgeIndex.permCongr.trans (permIndex 8)

def middleRankEquiv : (Fin 2 ↪ Mark 2 .x) ≃ Fin 12 :=
  (Equiv.embeddingCongr (.refl _) phaseMiddleIndex).trans middleIndex

def denseCornerStep (a : preservedPhase) (i : Fin 40320) : Fin 40320 :=
  cornerRankEquiv (markedPermutation a 3 .y * cornerRankEquiv.symm i)

def denseEdgeStep (a : preservedPhase) (i : Fin 40320) : Fin 40320 :=
  edgeRankEquiv (markedPermutation a 2 .y * edgeRankEquiv.symm i)

def denseMiddleStep (a : preservedPhase) (i : Fin 12) : Fin 12 :=
  middleRankEquiv ((middleRankEquiv.symm i).trans (markedPermutation a 2 .x).toEmbedding)

def denseStep (a : preservedPhase) (i : DensePhaseTwo) : DensePhaseTwo :=
  (denseCornerStep a i.1, denseEdgeStep a i.2.1, denseMiddleStep a i.2.2)

theorem denseStep_correct (a b : preservedPhase) :
    denseStep a (densePhaseTwo (phaseCoordinates b)) = densePhaseTwo (phaseCoordinates (a * b)) := by
  rw [phaseCoordinates_mul]
  change denseStep a
    (cornerRankEquiv (phaseCoordinates b).1, edgeRankEquiv (phaseCoordinates b).2.1,
      middleRankEquiv (phaseCoordinates b).2.2) = _
  simp only [denseStep, denseCornerStep, denseEdgeStep, denseMiddleStep, Equiv.symm_apply_apply]
  rfl

structure DenseTransition where
  corner : Vector (Fin 40320) 40320
  edge : Vector (Fin 40320) 40320
  middle : Vector (Fin 12) 12

def denseTransition (a : preservedPhase) : DenseTransition :=
  ⟨Vector.ofFn (denseCornerStep a), Vector.ofFn (denseEdgeStep a), Vector.ofFn (denseMiddleStep a)⟩

def DenseTransition.apply (t : DenseTransition) (i : DensePhaseTwo) : DensePhaseTwo :=
  (t.corner[i.1.val], t.edge[i.2.1.val], t.middle[i.2.2.val])

theorem denseTransition_correct (a : preservedPhase) (i : DensePhaseTwo) :
    (denseTransition a).apply i = denseStep a i := by
  rcases i with ⟨c, e, m⟩
  simp only [DenseTransition.apply, denseTransition, Vector.getElem_ofFn, denseStep, Fin.eta]

def DenseTransition.moveIndex (t : DenseTransition) (i : Fin 19508428800) :
    Fin 19508428800 :=
  densePhaseIndex (t.apply (densePhaseIndex.symm i))

theorem denseTransition_moveIndex (a b : preservedPhase) :
    (denseTransition a).moveIndex (denseRank b) = denseRank (a * b) := by
  simp only [DenseTransition.moveIndex, denseRank, Equiv.symm_apply_apply,
    denseTransition_correct, denseStep_correct]

def phaseTwoTransitions : List (Turn × DenseTransition) :=
  phaseTwoMoves.attach.map fun t => (t.val, denseTransition (phaseTwoTurn t.val t.property))

theorem phaseTwoTransitions_spec (t : Turn) (table : DenseTransition)
    (h : (t, table) ∈ phaseTwoTransitions) :
    ∃ ht : t ∈ phaseTwoMoves, table = denseTransition (phaseTwoTurn t ht) := by
  obtain ⟨move, _, he⟩ := List.mem_map.mp h
  have ht : move.val = t := congrArg Prod.fst he
  subst t
  refine ⟨move.property, ?_⟩
  exact congrArg Prod.snd he.symm

end Rubik.Cube.Odd.HTM
