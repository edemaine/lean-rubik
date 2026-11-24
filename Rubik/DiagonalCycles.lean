module

public import Rubik.DiagonalCycleData
public import Rubik.CenterGreedy
public import Rubik.WholeCube
import Mathlib.Tactic

/-! Lift the checked diagonal center cycles to arbitrary sized even cubes. -/

@[expose] public section

namespace Rubik.Cube

theorem liftOne_diagonalWire {m : ℕ} (d : Fin (m + 1)) (i : Fin 24) :
    liftOne d (diagonalWire i) = speffz d d i := by
  fin_cases i <;> rfl

def diagonalAtWord {m : ℕ} (d : Fin (m + 1)) (t : CenterTriple) : List (Move m) :=
  batchWord [d] [d] (diagonalCycleWord t)

private theorem diagonal_projection {m : ℕ} {e d : Fin (m + 1)} (he : e ≠ 0) (hd : d ≠ 0)
    (t : CenterTriple) :
    eval (projectMove e) (diagonalAtWord d t) =
      if e = d then eval permutation (diagonalAtWord (m := 1) 1 t)
      else eval permutation (batchWord (m := 1) [] [] (diagonalCycleWord t)) := by
  unfold diagonalAtWord
  rw [eval_projectBatch he [d] [d] (by simp) (by simp) (by simp [hd.symm]) (by simp [hd.symm])]
  by_cases h : e = d <;> simp [activeDepth, h]

private theorem diagonal_away_offDiag {m : ℕ} {d e a : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (ha : a ≠ 0)
    (t : CenterTriple) (ht : usableTriple t = true) (k : Fin 24) :
    eval permutation (diagonalAtWord a t) (speffz d e k) = speffz d e k := by
  have hc := diagonalCycleWord_correct t ht
  simp only [checkDiagonal, Bool.and_eq_true_iff] at hc
  let small := restrictDepths d e [a]
  have hsub : small ∈ properReferenceSubsets := by
    by_cases hda : d = a <;> by_cases hea : e = a
    · exact (hde (hda.trans hea.symm)).elim
    all_goals simp [small, restrictDepths, properReferenceSubsets, instantiateDepth, hda, hea]
  have hq := List.all_eq_true.mp hc.2.2.2.2 _ hsub
  have hfix := Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp hq k (List.mem_finRange k)))
  have hrel := mapSticker_batchWord hd he hde [a] [a] (by simp) (by simp)
    (by simp [ha.symm]) (by simp [ha.symm]) (diagonalCycleWord t) (speffz 1 2 k)
  change mapSticker _ _ (eval permutation (batchWord small small _) (speffz 1 2 k)) = _ at hrel
  rw [hfix, mapSpeffz] at hrel
  exact hrel.symm

theorem diagonalAtWord_correct {m : ℕ} (hm : 0 < m) {d : Fin (m + 1)} (hd : d ≠ 0)
    (t : CenterTriple) (ht : usableTriple t = true) :
    (diagonalAtWord d t).length ≤ 12 ∧
    (∀ k : Fin 24, eval permutation (diagonalAtWord d t) (speffz d d k) =
      speffz d d (cycle t.1 t.2.1 t.2.2 k)) ∧
    ∀ s : Sticker m, (∀ k : Fin 24, speffz d d k ≠ s) →
      eval permutation (diagonalAtWord d t) s = s := by
  have hc := diagonalCycleWord_correct t ht
  simp only [checkDiagonal, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at hc
  refine ⟨?_, ?_, ?_⟩
  · simpa only [diagonalAtWord, singletonBatch_length] using hc.1
  · intro k
    rw [← liftOne_diagonalWire d k, ← liftOne_projectWord hd, diagonal_projection hd hd,
      ite_eq_left rfl, ← liftOne_diagonalWire d (cycle t.1 t.2.1 t.2.2 k)]
    exact congrArg (liftOne d) (Subtype.ext
      (beq_iff_eq.mp (List.all_eq_true.mp hc.2.1 k (List.mem_finRange k))))
  · intro s hs
    rcases sticker_covered hm s with ⟨i, hi⟩ | ⟨i, j, k, hij, rfl⟩
    · obtain ⟨ref, rfl⟩ := liftOne_surjective_on i.succ s hi
      rw [← liftOne_projectWord (Fin.succ_ne_zero i), diagonal_projection (Fin.succ_ne_zero i) hd]
      by_cases he : i.succ = d
      · rw [ite_eq_left he]
        apply congrArg
        apply fixes_of_moved_filter_empty _ _ hc.2.2.1
        apply Bool.eq_false_iff.mpr
        intro hh
        obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hh
        have hEq : ref = diagonalWire k := Subtype.ext (beq_iff_eq.mp hk)
        exact hs k (by rw [← he, ← liftOne_diagonalWire, hEq])
      · rw [ite_eq_right he]
        apply congrArg
        apply fixes_of_moved_filter_empty (batchWord (m := 1) [] [] (diagonalCycleWord t)) (fun _ => True)
        · simpa only [Finset.filter_true] using hc.2.2.2.1
        · trivial
    · exact diagonal_away_offDiag (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)
        (fun heq => hij (Fin.succ_injective m heq)) hd t ht k

theorem usable_diagonal_perm {m : ℕ} (hm : 0 < m) {d : Fin (m + 1)} (hd : d ≠ 0)
    {p : Equiv.Perm (Fin 24)} (hp : UsableCycle Network.orbitTarget p) :
    ∃ w : List (Move m), w.length ≤ 12 ∧
      (∀ k : Fin 24, eval permutation w (speffz d d k) = speffz d d (p k)) ∧
      ∀ s : Sticker m, (∀ k : Fin 24, speffz d d k ≠ s) → eval permutation w s = s := by
  obtain ⟨t, ht, rfl⟩ := usableCycle_representation hp
  exact ⟨diagonalAtWord d t, diagonalAtWord_correct hm hd t ht⟩

end Rubik.Cube
