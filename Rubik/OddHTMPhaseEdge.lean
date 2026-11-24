module

public import Rubik.OddHTMPhaseDecode
import Mathlib.Tactic

/-! Phase-one moves on the four middle-edge slots and twelve flip bits.
The pull permutation is shared by both masks. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

structure PhaseEdgeMove where
  pull : Array EdgeMask
  flip : EdgeMask

def phaseEdgeMove (t : Turn) : PhaseEdgeMove :=
  let a := generatorEdgeAction (inverseTurn t)
  ⟨maskTable (shuffleMask a.piece), Network.pack fun i => orientationBit (a.flip i)⟩

def PhaseEdgeMove.step (move : PhaseEdgeMove) (key : CoverKey) : CoverKey :=
  (maskLookup move.pull key.1, maskLookup move.pull key.2 ^^^ move.flip)

theorem edgeOccupants_append_turn (w : List Turn) (t : Turn) :
    edgeOccupants (w ++ [t]) = (edgeOccupants w).comp (generatorEdgeAction (inverseTurn t)) := by
  simp only [edgeOccupants, undo, List.reverse_append, List.reverse_singleton,
    List.map_cons, List.singleton_append, wordEdgeAction]

private theorem phaseEdgeMove_composition (t : Turn) (a : EdgeAction) :
    (phaseEdgeMove t).step a.pattern.coverKey =
      (a.comp (generatorEdgeAction (inverseTurn t))).pattern.coverKey := by
  let turn := generatorEdgeAction (inverseTurn t)
  simp only [phaseEdgeMove, PhaseEdgeMove.step, EdgePattern.coverKey, maskLookup_table]
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro n hn
    let i : EdgeIndex := ⟨n, hn⟩
    change (shuffleMask turn.piece (packFamily a.pattern .y)).getLsbD i.val = _
    rw [shuffleMask_bit, packFamily_bit]
    change _ = (packFamily (a.comp turn).pattern .y).getLsbD i.val
    rw [packFamily_bit]
    rfl
  · apply BitVec.eq_of_getLsbD_eq
    intro n hn
    let i : EdgeIndex := ⟨n, hn⟩
    change (shuffleMask turn.piece (packFlips a.pattern) ^^^
      Network.pack (fun i => orientationBit (turn.flip i))).getLsbD i.val =
      (packFlips (a.comp turn).pattern).getLsbD i.val
    rw [BitVec.getLsbD_xor, shuffleMask_bit, Network.getLsbD_pack, packFlips_bit, packFlips_bit]
    change (orientationBit (a.flip (turn.piece i)) ^^ orientationBit (turn.flip i)) =
      orientationBit (turn.flip i + a.flip (turn.piece i))
    rw [orientationBit_add, Bool.xor_comm]

theorem phaseEdgeMove_word (w : List Turn) (t : Turn) :
    (phaseEdgeMove t).step (wordEdgePattern w).coverKey =
      (wordEdgePattern (w ++ [t])).coverKey := by
  unfold wordEdgePattern
  rw [edgeOccupants_append_turn]
  exact phaseEdgeMove_composition t (edgeOccupants w)

end Rubik.Cube.Odd.HTM
