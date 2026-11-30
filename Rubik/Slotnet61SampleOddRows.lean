module

public import Rubik.Slotnet61SampleRows
import Mathlib.Tactic

/-! Install the same sampled permutations on the ordinary depths of an odd
cube while preserving its exceptional stickers and its axial centers. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open SlotnetRowRandomization

def liftOddRow {m : ℕ} (d : Fin (m + 1)) (t : Odd.Move 1) : Odd.Move m :=
  (t.1, t.2.1.map (mapCoord (untagDepth d)), t.2.2)

private theorem liftOddRow_local {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (e : Fin (m + 1)) (t : Odd.Move 1) :
    Odd.localAction (some e) (liftOddRow d t) =
      Odd.localAction (if e = d then some 1 else none) t := by
  rcases t with ⟨a, _ | ⟨k, b⟩, θ⟩
  · simp [liftOddRow, Odd.localAction]
  fin_cases k <;> by_cases he : e = d <;>
    simp [liftOddRow, mapCoord, untagDepth, Odd.localAction, hd, he]

private theorem liftOddRow_ordinary {m : ℕ} (d : Fin (m + 1)) (t : Odd.Move 1) :
    ordinaryTurn (liftOddRow d t) =
      batchWord [d.castSucc] [] (ordinaryTurn t) := by
  rcases t with ⟨a, _ | ⟨k, b⟩, θ⟩
  · rfl
  fin_cases k <;> rfl

noncomputable def sampleOddAt {m : ℕ} (choices : Fin (m + 1) → EvenWires)
    (d : Fin m) : List (Odd.Move m) :=
  (oddSampleWord (choices d.castSucc)).map (liftOddRow d.succ)

noncomputable def sampleOddRows {m : ℕ} (choices : Fin (m + 1) → EvenWires) : List (Odd.Move m) :=
  (List.finRange m).flatMap (sampleOddAt choices)

noncomputable def oddSampleWordBound : ℕ := (Finset.univ : Finset EvenWires).sup fun p => (oddSampleWord p).length

theorem sampleOddRows_length_le {m : ℕ} (choices : Fin (m + 1) → EvenWires) :
    (sampleOddRows choices).length ≤ m * oddSampleWordBound := by
  have h (rows : List (Fin m)) :
      (rows.flatMap (sampleOddAt choices)).length ≤ rows.length * oddSampleWordBound := by
    induction rows with
    | nil => simp
    | cons d rows ih =>
      have hd : (oddSampleWord (choices d.castSucc)).length ≤ oddSampleWordBound :=
        Finset.le_sup (f := fun p : EvenWires => (oddSampleWord p).length) (Finset.mem_univ _)
      simp only [List.flatMap_cons, List.length_append, sampleOddAt, List.length_map,
        List.length_cons, Nat.succ_mul]
      omega
  simpa [sampleOddRows] using h (List.finRange m)

private theorem sampleOddAt_local {m : ℕ} (choices : Fin (m + 1) → EvenWires)
    (d : Fin m) (e : Fin (m + 1)) :
    eval (Odd.localAction (some e)) (sampleOddAt choices d) = 1 := by
  let w := oddSampleWord (choices d.castSucc)
  have h (ts : List (Odd.Move 1)) :
      eval (Odd.localAction (some e)) (ts.map (liftOddRow d.succ)) =
        eval (Odd.localAction (if e = d.succ then some 1 else none)) ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons, eval_cons, ih, liftOddRow_local d.succ_ne_zero]
  exact (h w).trans (oddSampleWord_local _ _)

theorem sampleOddRows_fixes {m : ℕ} (choices : Fin (m + 1) → EvenWires)
    (e : Fin (m + 1)) (he : e ≠ 0) (s : Odd.Sticker m) (hs : Odd.LocalSticker e s) :
    eval Odd.permutation (sampleOddRows choices) s = s := by
  obtain ⟨r, rfl⟩ := Odd.liftOne_surjective e s hs
  have h (rows : List (Fin m)) :
      eval (Odd.localAction (some e)) (rows.flatMap (sampleOddAt choices)) = 1 := by
    induction rows with
    | nil => rfl
    | cons d rows ih => simp only [List.flatMap_cons, eval_append, ih, sampleOddAt_local, mul_one]
  rw [← Odd.liftOne_word he, sampleOddRows, h, Equiv.Perm.one_apply]

private theorem sampleOddAt_ordinary {m : ℕ} (choices : Fin (m + 1) → EvenWires) (d : Fin m) :
    ordinaryWord (sampleOddAt choices d) = sampleAt choices d.castSucc := by
  let w := oddSampleWord (choices d.castSucc)
  have h (ts : List (Odd.Move 1)) :
      ordinaryWord (ts.map (liftOddRow d.succ)) = batchWord [d.castSucc.succ] [] (ordinaryWord ts) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change ordinaryTurn (liftOddRow d.succ t) ++ ordinaryWord (ts.map (liftOddRow d.succ)) =
        batchWord [d.castSucc.succ] [] (ordinaryTurn t ++ ordinaryWord ts)
      rw [liftOddRow_ordinary, ih]
      exact List.flatMap_append.symm
  exact h w

private theorem sampleOddRows_ordinary {m : ℕ} (choices : Fin (m + 1) → EvenWires) :
    ordinaryWord (sampleOddRows choices) =
      ((List.finRange m).map Fin.castSucc).flatMap (sampleAt choices) := by
  have h (rows : List (Fin m)) :
      ordinaryWord (rows.flatMap (sampleOddAt choices)) =
        (rows.map Fin.castSucc).flatMap (sampleAt choices) := by
    induction rows with
    | nil => rfl
    | cons d rows ih =>
      simp only [List.flatMap_cons, ordinaryWord_append, sampleOddAt_ordinary, List.map_cons, ih]
  exact h (List.finRange m)

private theorem expand_eq_ordinary {m : ℕ} (word : List (Odd.Move m))
    (s : Sticker (m + 1)) (hs : DepthsIn (· ≠ Fin.last (m + 1)) s) :
    eval permutation (word.flatMap Odd.expandMove) s = eval permutation (ordinaryWord word) s := by
  induction word generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨a, _ | ⟨d, b⟩, θ⟩
    · have hno (side : Bool) : coordinate a s.val.1 ≠ (Fin.last (m + 1), side) :=
        fun he => hs a (congrArg Prod.fst he)
      change eval permutation
        ([(a, (Fin.last (m + 1), false), θ), (a, (Fin.last (m + 1), true), θ)] ++
          ts.flatMap Odd.expandMove) s = eval permutation (ordinaryWord ts) s
      rw [eval_append, eval_cons, eval_singleton, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        permutation_off_layer _ _ _ _ (hno false), permutation_off_layer _ _ _ _ (hno true)]
      exact ih s hs
    · let first : Move (m + 1) := (a, (d.castSucc, b), θ)
      change eval permutation (first :: ts.flatMap Odd.expandMove) s =
        eval permutation (first :: ordinaryWord ts) s
      simp only [eval_cons, Equiv.Perm.mul_apply]
      exact ih _ (word_depthsIn [first] s hs)

private theorem finRange_castSucc_last (m : ℕ) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    apply Fin.ext
    rw [List.getElem_finRange]
    by_cases h : i < m
    · have hleft : i < ((List.finRange m).map Fin.castSucc).length := by simpa using h
      rw [List.getElem_append_left hleft, List.getElem_map, List.getElem_finRange]
      rfl
    · have he : i = m := by simp at hi; omega
      subst i
      rw [List.getElem_append_right (by simp)]
      simp

/-- The odd sampled word induces the same permutation as the even sampling
word on any ordinary off-diagonal center orbit of the padded cube. -/
theorem sampleOddRows_padded {m : ℕ} (choices : Fin (m + 1) → EvenWires)
    (d e : Fin (m + 1)) (hd : d ≠ Fin.last m) (he : e ≠ Fin.last m) (hne : d ≠ e) (i : Fin 24) :
    eval permutation ((sampleOddRows choices).flatMap Odd.expandMove) (speffz e.succ d.succ i) =
      eval permutation (sampleRows choices) (speffz e.succ d.succ i) := by
  have hmid : DepthsIn (· ≠ Fin.last (m + 1)) (speffz e.succ d.succ i) := by
    intro a
    rcases Odd.speffz_depths e.succ d.succ i a with h | h | h
    · rw [h]; exact Fin.ne_of_val_ne (by simp)
    · rw [h]; exact fun he' => he (Fin.succ_injective _ he')
    · rw [h]; exact fun hd' => hd (Fin.succ_injective _ hd')
  rw [expand_eq_ordinary _ _ hmid, sampleOddRows_ordinary, sampleRows, finRange_castSucc_last,
    List.flatMap_append, List.flatMap_singleton, eval_append, Equiv.Perm.mul_apply]
  obtain ⟨j, hj⟩ := word_preserves_orbit e.succ d.succ
    (((List.finRange m).map Fin.castSucc).flatMap (sampleAt choices)) i
  rw [hj]
  symm
  exact (sampleWord_realizes (choices (Fin.last m))).other_cell_fixed
    d.succ_ne_zero e.succ_ne_zero (fun h => hne (Fin.succ_injective _ h)) (Fin.last m).succ_ne_zero
    (fun h => hd (Fin.succ_injective _ h).symm) (fun h => he (Fin.succ_injective _ h).symm) j

theorem sampleOddRows_color {m : ℕ} (choices : Fin (m + 1) → EvenWires)
    (d e : Fin (m + 1)) (hd : d ≠ Fin.last m) (he : e ≠ Fin.last m) (hne : d ≠ e)
    (q : State (m + 1)) :
    orbitColor e.succ d.succ (execute ((sampleOddRows choices).flatMap Odd.expandMove) q) =
      orbitColor e.succ d.succ (execute (sampleRows choices) q) := by
  funext i
  obtain ⟨j, hj⟩ := word_preserves_orbit e.succ d.succ (undo inverse (sampleRows choices)) i
  rw [eval_undo _ _ inverse_perm] at hj
  change (eval permutation (sampleRows choices)).symm (speffz e.succ d.succ i) =
    speffz e.succ d.succ j at hj
  have h := sampleOddRows_padded choices d e hd he hne j
  rw [← hj, Equiv.apply_symm_apply] at h
  have heq := (Equiv.symm_apply_eq _).mpr h.symm
  exact congrArg q heq

end Rubik.Cube.Slotnet61
