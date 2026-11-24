module

public import Rubik.CornerModel
public import Rubik.NetworkColor
public meta import Rubik.CornerModel
public meta import Rubik.NetworkColor
import Mathlib.Data.List.Permutation
import Mathlib.Tactic

/-! The checked path tables for the two corner-solving phases. -/

@[expose] public section

namespace Rubik.Cube

open Equiv Equiv.Perm Network

def cornerMoves : List (Move 0) := do
  let axis ← [Axis.x, Axis.y, Axis.z]
  let side ← [false, true]
  let angle ← [Angle.positive, Angle.half, Angle.negative]
  [(axis, (0, side), angle)]

theorem cornerMoves_mem (t : Move 0) : t ∈ cornerMoves := by
  rcases t with ⟨a, ⟨d, s⟩, angle⟩
  have hd : d = 0 := Fin.ext (by
    have := d.isLt
    change d.val < 1 at this
    change d.val = 0
    omega)
  subst d
  cases a <;> cases s <;> cases angle <;> decide

def follow {S : Type*} (step : Move 0 → S → S) (word : List (Move 0)) (s : S) : S :=
  word.foldl (fun v t => step t v) s

def cornerSearch {S : Type*} [BEq S] [Hashable S] (step : Move 0 → S → S)
    (root : S) (alphabet : List (Move 0)) (rounds : ℕ) :
    Std.HashMap S (List (Move 0)) := Id.run do
  let mut table : Std.HashMap S (List (Move 0)) := (∅ : Std.HashMap S (List (Move 0))).insert root []
  let mut frontier := [root]
  for _ in [:rounds] do
    let mut next := []
    for s in frontier do
      let pre := table[s]?.getD []
      for t in alphabet do
        let k := step t s
        if !table.contains k then
          table := table.insert k (pre ++ [t])
          next := k :: next
    frontier := next
  return table

def checkCornerPaths {S : Type*} [BEq S] [Hashable S] (step : Move 0 → S → S)
    (root : S) (d : ℕ) (table : Std.HashMap S (List (Move 0))) : Bool :=
  table.toList.all fun (s, w) => decide (w.length ≤ d) && (follow step w root == s)

def cornerOrient (p : Perm (Fin 24)) (s : BitVec 24) : BitVec 24 :=
  pack fun k => s.getLsbD (p.symm k).val

def cornerMarkerMask : BitVec 24 := pack fun k => k.val % 3 == 0

def cornerOrientStep (t : Move 0) : BitVec 24 → BitVec 24 :=
  cornerOrient (cornerTurn t)

def cornerOrientationPaths : Std.HashMap (BitVec 24) (List (Move 0)) :=
  cornerSearch cornerOrientStep cornerMarkerMask cornerMoves 6

theorem cornerOrientationPaths_valid :
    checkCornerPaths cornerOrientStep cornerMarkerMask 6 cornerOrientationPaths = true := by
  decide +native

theorem cornerOrientationPaths_closed :
    cornerOrientationPaths[cornerMarkerMask]?.isSome &&
      cornerOrientationPaths.toList.all (fun (s, _) => cornerMoves.all fun t =>
        cornerOrientationPaths[cornerOrientStep t s]?.isSome) = true := by
  decide +native

def cornerPermStep (t : Move 0) (ms : List (Fin 24)) : List (Fin 24) :=
  ms.map (cornerTurn t)

def orientationPreservingMoves : List (Move 0) :=
  cornerMoves.filter fun t => cornerOrientStep t cornerMarkerMask == cornerMarkerMask

def cornerPermutationPaths : Std.HashMap (List (Fin 24)) (List (Move 0)) :=
  cornerSearch cornerPermStep cornerMarkers orientationPreservingMoves 13

theorem cornerPermutationPaths_valid :
    checkCornerPaths cornerPermStep cornerMarkers 13 cornerPermutationPaths = true := by
  decide +native

theorem cornerPermutationPaths_covers :
    cornerMarkers.permutations.all (fun ms => cornerPermutationPaths[ms]?.isSome) = true := by
  decide +native

end Rubik.Cube
