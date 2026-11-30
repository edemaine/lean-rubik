module

public import Rubik.Slotnet61IntegerSelection
import Mathlib.Tactic

/-! The machine processes depths in increasing order. These are the
partial assignments before and after each depth. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores

variable {m : ℕ}

noncomputable def assignStep (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (alphabet : List EvenWires) (p : Fin m → Option EvenWires) (j : Fin m) : Fin m → Option EvenWires :=
  if (p j).isSome then p else Function.update p j (some (choose u scramble blocks j p alphabet))

noncomputable def assignmentPrefix (u : ℕ) (scramble : List (Move m))
    (blocks : List (SelectionBlock m)) (alphabet : List EvenWires) (length : ℕ) :
    Fin m → Option EvenWires :=
  ((List.finRange m).take length).foldl (assignStep u scramble blocks alphabet) (fun _ => none)

@[simp] theorem assignmentPrefix_zero (u : ℕ) (scramble : List (Move m))
    (blocks : List (SelectionBlock m)) (alphabet : List EvenWires) :
    assignmentPrefix u scramble blocks alphabet 0 = fun _ => none := by
  simp [assignmentPrefix]

private theorem assignStep_frame (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (alphabet : List EvenWires) (p : Fin m → Option EvenWires) (j k : Fin m) (hne : k ≠ j) :
    assignStep u scramble blocks alphabet p j k = p k := by
  unfold assignStep
  split <;> simp [Function.update_of_ne hne]

theorem assignmentPrefix_unset (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (alphabet : List EvenWires) {length : ℕ} (j : Fin m) (hj : length ≤ j.val) :
    assignmentPrefix u scramble blocks alphabet length j = none := by
  have hn : j ∉ (List.finRange m).take length := by
    intro h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    have hlen := List.length_take_le length (List.finRange m)
    have he' : i = j.val := by
      rw [List.getElem_take] at he
      simpa [List.finRange] using congrArg Fin.val he
    omega
  unfold assignmentPrefix
  let ds := (List.finRange m).take length
  have h (ds : List (Fin m)) (p : Fin m → Option EvenWires) (hj : j ∉ ds) :
      (ds.foldl (assignStep u scramble blocks alphabet) p) j = p j := by
    induction ds generalizing p with
    | nil => rfl
    | cons k ks ih =>
      have hn : j ≠ k := fun he => hj (by simp [he])
      have hm : j ∉ ks := fun h => hj (List.mem_cons_of_mem _ h)
      rw [List.foldl_cons, ih _ hm, assignStep_frame _ _ _ _ _ _ _ hn]
  exact h ds (fun _ => none) hn

theorem assignmentPrefix_succ (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (alphabet : List EvenWires) (j : Fin m) :
    let p := assignmentPrefix u scramble blocks alphabet j.val
    assignmentPrefix u scramble blocks alphabet (j.val + 1) =
      Function.update p j (some (choose u scramble blocks j p alphabet)) := by
  have hi : j.val < (List.finRange m).length := by simpa only [List.length_finRange] using j.isLt
  have htake : (List.finRange m).take (j.val + 1) = (List.finRange m).take j.val ++ [j] := by
    rw [List.take_add, List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
    simp [List.finRange]
  have hz := assignmentPrefix_unset u scramble blocks alphabet j le_rfl
  dsimp only [assignmentPrefix] at hz
  unfold assignmentPrefix
  simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, assignStep]
  rw [hz]
  rfl

theorem assignmentPrefix_complete (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (alphabet : List EvenWires) (j : Fin m) :
    (assignmentPrefix u scramble blocks alphabet m j).getD 1 =
      assignment u scramble blocks alphabet j := by
  simp only [assignmentPrefix, ← List.length_finRange (n := m), List.take_length]
  rfl

theorem assignmentPrefix_some (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (alphabet : List EvenWires) (k : Fin m) :
    assignmentPrefix u scramble blocks alphabet m k = some (assignment u scramble blocks alphabet k) := by
  have h (n : ℕ) (hn : n ≤ m) (hk : k.val < n) :
      ∃ a, assignmentPrefix u scramble blocks alphabet n k = some a := by
    induction n with
    | zero => omega
    | succ n ih =>
      let j : Fin m := ⟨n, by omega⟩
      rw [show n + 1 = j.val + 1 from rfl, assignmentPrefix_succ]
      by_cases he : k = j
      · rw [he]
        exact ⟨_, Function.update_self ..⟩
      · rw [Function.update_of_ne he]
        have hj : k.val ≠ n := fun h => he (Fin.ext h)
        exact ih (by omega) (by omega)
  obtain ⟨a, ha⟩ := h m le_rfl k.isLt
  have hk := assignmentPrefix_complete u scramble blocks alphabet k
  rw [ha, Option.getD_some] at hk
  rw [ha, hk]

end Rubik.Cube.Slotnet61.IntegerScores
