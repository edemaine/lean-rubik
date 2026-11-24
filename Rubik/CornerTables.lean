module

public import Rubik.CornerPermutation
public import Rubik.NetworkColor
public meta import Rubik.CornerPermutation
public meta import Rubik.NetworkColor
import Mathlib.Data.List.Permutation
import Mathlib.Tactic

/-! Executable path tables for the two corner-solving phases. -/

@[expose] public section

namespace Rubik.Cube

open Equiv Equiv.Perm Network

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

def cornerOrientationPaths : Std.HashMap (BitVec 24) (List (Move 0)) :=
  cornerSearch cornerOrientStep cornerMarkerMask cornerMoves 6

def cornerPermStep (t : Move 0) (ms : List (Fin 24)) : List (Fin 24) :=
  ms.map (cornerTurn t)

def orientationPreservingMoves : List (Move 0) :=
  cornerMoves.filter fun t => cornerOrientStep t cornerMarkerMask == cornerMarkerMask

def cornerPermutationPaths : Std.HashMap (List (Fin 24)) (List (Move 0)) :=
  cornerSearch cornerPermStep cornerMarkers orientationPreservingMoves 13

end Rubik.Cube
