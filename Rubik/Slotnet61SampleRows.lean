module

public import Rubik.Slotnet61ColorSampling
public import Rubik.CenterOrbit
import Mathlib.Tactic

/-! Scramble the center orbits by choosing a word at each interior depth.
In the projection to a particular orbit, only its two depths contribute. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open SlotnetRowRandomization

noncomputable section

def sampleAt {m : ℕ} (choices : Fin m → EvenWires) (row : Fin m) : List (Move m) :=
  batchWord [row.succ] [] (sampleWord (choices row))

def sampleRows {m : ℕ} (choices : Fin m → EvenWires) : List (Move m) :=
  (List.finRange m).flatMap (sampleAt choices)

private theorem batchWord_single_row_length {m : ℕ} (d : Fin (m + 1)) (w : List (Move 2)) :
    (batchWord [d] [] w).length ≤ w.length := by
  induction w with
  | nil => simp [batchWord]
  | cons t ts ih =>
    rcases t with ⟨a, ⟨k, s⟩, q⟩
    fin_cases k <;> simp [batchWord, expandReferenceTurn, depthsFor, layerWord, batchWord] at ih ⊢ <;>
      omega

theorem sampleAt_length_le {m : ℕ} (choices : Fin m → EvenWires) (row : Fin m) :
    (sampleAt choices row).length ≤ sampleWordBound :=
  (batchWord_single_row_length _ _).trans (sampleWord_length_le _)

theorem sampleRows_length_le {m : ℕ} (choices : Fin m → EvenWires) :
    (sampleRows choices).length ≤ m * sampleWordBound := by
  have hs (rows : List (Fin m)) :
      (rows.flatMap (sampleAt choices)).length ≤ rows.length * sampleWordBound := by
    induction rows with
    | nil => simp
    | cons r rs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hr := sampleAt_length_le choices r
      omega
  simpa [sampleRows] using hs (List.finRange m)

private theorem sampleAt_fixes_exceptional {m : ℕ} (hm : 2 ≤ m)
    (choices : Fin m → EvenWires) (row d : Fin m) (s : Sticker m) (hs : OneDepth d.succ s) :
    eval permutation (sampleAt choices row) s = s := by
  have hw := sampleWord_realizes (choices row)
  by_cases h : row = d
  · subst row
    have hother : ∃ a : Fin m, d ≠ a := by
      let a : Fin m := ⟨0, by omega⟩
      let b : Fin m := ⟨1, by omega⟩
      by_cases hd : d = a
      · have hab : a ≠ b := by
          intro he
          have hv := congrArg Fin.val he
          change 0 = 1 at hv
          omega
        exact ⟨b, hd ▸ hab⟩
      · exact ⟨a, hd⟩
    obtain ⟨other, hone⟩ := hother
    exact hw.exceptional_fixed_at d.succ_ne_zero other.succ_ne_zero
      (fun h => hone (Fin.succ_injective _ h)) s (Or.inl hs)
  · exact hw.exceptional_fixed_at row.succ_ne_zero d.succ_ne_zero
      (fun h' => h (Fin.succ_injective _ h')) s (Or.inr hs)

theorem sampleRows_fixes_exceptional {m : ℕ} (hm : 2 ≤ m)
    (choices : Fin m → EvenWires) (d : Fin m) (s : Sticker m) (hs : OneDepth d.succ s) :
    eval permutation (sampleRows choices) s = s := by
  have h (rows : List (Fin m)) : eval permutation (rows.flatMap (sampleAt choices)) s = s := by
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons, eval_append, Equiv.Perm.mul_apply,
        sampleAt_fixes_exceptional hm choices r d s hs, ih]
  exact h (List.finRange m)

/-- On an off-diagonal center orbit, delete the sampled words at every depth
except the two depths of that orbit. -/
theorem sampleRows_local {m : ℕ} (choices : Fin m → EvenWires)
    (d e : Fin m) (hne : d ≠ e) (i : Fin 24) :
    eval permutation (sampleRows choices) (speffz e.succ d.succ i) =
      eval permutation (((List.finRange m).filter fun r => r == d || r == e).flatMap
        (sampleAt choices)) (speffz e.succ d.succ i) := by
  have h (rows : List (Fin m)) (i : Fin 24) :
      eval permutation (rows.flatMap (sampleAt choices)) (speffz e.succ d.succ i) =
        eval permutation ((rows.filter fun r => r == d || r == e).flatMap
          (sampleAt choices)) (speffz e.succ d.succ i) := by
    induction rows generalizing i with
    | nil => rfl
    | cons r rs ih =>
      by_cases hhit : r = d ∨ r = e
      · have hb : (r == d || r == e) = true := by simpa using hhit
        obtain ⟨j, hj⟩ := word_preserves_orbit e.succ d.succ (sampleAt choices r) i
        simpa only [List.filter_cons, hb, Bool.true_eq, ite_eq_left, List.flatMap_cons, eval_append,
          Equiv.Perm.mul_apply, hj] using ih j
      · have hb : (r == d || r == e) = false := by simpa using hhit
        have hfix : eval permutation (sampleAt choices r) (speffz e.succ d.succ i) =
            speffz e.succ d.succ i :=
          (sampleWord_realizes (choices r)).other_cell_fixed d.succ_ne_zero e.succ_ne_zero
            (fun h => hne (Fin.succ_injective _ h)) r.succ_ne_zero
            (fun h => hhit (Or.inl (Fin.succ_injective _ h)))
            (fun h => hhit (Or.inr (Fin.succ_injective _ h))) i
        simpa only [List.filter_cons, hb, Bool.false_eq_true, ite_false, List.flatMap_cons,
          eval_append, Equiv.Perm.mul_apply, hfix] using ih i
  exact h (List.finRange m) i

end

end Rubik.Cube.Slotnet61
