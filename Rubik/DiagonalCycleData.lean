module

public import Rubik.CenterCycles
public import Rubik.ExceptionalBatch
public meta import Rubik.CenterCycles
public meta import Rubik.ExceptionalBatch
import Mathlib.Tactic

/-! Reference certificates for cycling only a single shared-depth center orbit. -/

@[expose] public section

namespace Rubik.Cube

def diagonalSeeds : List (List (Move 2)) :=
  representatives.take 4 ++ representatives.drop 5 ++
    [(parseReferenceWord "2U L 3B L' 2U' L 3B' L'").getD [], oppositeDiagonalSeed]

def diagonalWire (i : Fin 24) : Sticker 1 := speffz 1 1 i

def diagonalIndex (s : Sticker 1) (fallback : Fin 24) : Fin 24 :=
  ((List.finRange 24).find? (fun j => (diagonalWire j).val == s.val)).getD fallback

def diagonalAction (p : Equiv.Perm (Sticker 1)) (i : Fin 24) : Fin 24 :=
  diagonalIndex (p (diagonalWire i)) i

def diagonalCycleWords : Std.HashMap CenterTriple (List (Move 2)) := Id.run do
  let setups := centerSetups.map fun u =>
    (u, ((List.finRange 24).map (diagonalAction (eval permutation (batchWord [1] [1] u)))).toArray)
  let mut table := (∅ : Std.HashMap CenterTriple (List (Move 2)))
  for word in centerVariantsUsing diagonalSeeds do
    let p := eval permutation (batchWord [1] [1] word)
    let shifted := (List.finRange 24).filter fun i => (p (diagonalWire i)).val != (diagonalWire i).val
    if let [a, _, _] := shifted then
      let b := diagonalAction p a
      let c := diagonalAction p b
      for (u, action) in setups do
        let t := canonicalTriple (action[a.val]?.getD a) (action[b.val]?.getD b)
          (action[c.val]?.getD c)
        if usableTriple t && !table.contains t then
          let candidate := mergeSliceTurns (undo inverse u ++ word ++ u)
          if candidate.length ≤ 12 then
            table := table.insert t candidate
  return table

def diagonalCycleWord (t : CenterTriple) : List (Move 2) := diagonalCycleWords[t]?.getD []

def onDiagonal (s : Sticker 1) : Bool :=
  (List.finRange 24).any fun i => s.val == (diagonalWire i).val

def properReferenceSubsets : List (List (Fin 3)) := [[], [1], [2]]

def checkDiagonal (t : CenterTriple) (w : List (Move 2)) : Bool :=
  let p := cycle t.1 t.2.1 t.2.2
  let active := batchWord (m := 1) [1] [1] w
  decide (w.length ≤ 12) &&
  ((List.finRange 24).all (fun i =>
    (eval permutation active (diagonalWire i)).val == (diagonalWire (p i)).val) &&
  (((moved active).filter fun s => onDiagonal s = false).card == 0 &&
  ((moved (batchWord (m := 1) [] [] w)).card == 0 &&
  properReferenceSubsets.all (fun depths => (List.finRange 24).all fun i =>
    (eval permutation (batchWord depths depths w) (speffz 1 2 i)).val == (speffz 1 2 i).val))))

theorem diagonalCycleWords_check :
    usableCenterTriples.all (fun t => checkDiagonal t (diagonalCycleWord t)) = true := by
  decide +native

theorem diagonalCycleWord_correct (t : CenterTriple) (ht : usableTriple t = true) :
    checkDiagonal t (diagonalCycleWord t) = true := by
  have hmem : t ∈ usableCenterTriples := by
    rcases t with ⟨a, b, c⟩
    simp only [usableCenterTriples, List.bind_eq_flatMap, List.mem_flatMap]
    exact ⟨a, List.mem_finRange a, b, List.mem_finRange b, c, List.mem_finRange c, by simp [ht]⟩
  exact List.all_eq_true.mp diagonalCycleWords_check t hmem

end Rubik.Cube
