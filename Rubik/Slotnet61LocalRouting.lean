module

public import Rubik.Slotnet61RowSelection
import Rubik.CenterPairReplay
import Mathlib.Tactic

/-! Replay a sampled orbit using only its original 24 colors, two alphabet
letters and the order of the depths. All routing lookup indices therefore
belong to fixed finite types. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open SlotnetRowRandomization

theorem exists_columnWire (b : EvenWires) :
    ∃ p : Equiv.Perm (Fin 24), ∀ i,
      eval permutation (batchWord [2] [] (sampleWord b)) (speffz (m := 2) 2 1 i) =
        speffz 2 1 (p i) := by
  choose p hp using fun i : Fin 24 =>
    word_preserves_orbit (m := 2) 2 1 (batchWord [2] [] (sampleWord b)) i
  have hi : Function.Injective p := by
    intro i j h
    apply speffz_injective (m := 2) 2 1
    apply (eval permutation (batchWord (m := 2) [2] [] (sampleWord b))).injective
    rw [hp, hp, h]
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi), hp⟩

noncomputable def columnWire (b : EvenWires) : Equiv.Perm (Fin 24) :=
  Classical.choose (exists_columnWire b)

private theorem columnWire_action {m : ℕ} (r c : Fin m) (hrc : r ≠ c)
    (b : EvenWires) (i : Fin 24) :
    eval permutation (batchWord [c.succ] [] (sampleWord b)) (speffz c.succ r.succ i) =
      speffz c.succ r.succ (columnWire b i) := by
  have hne : r.succ ≠ c.succ := fun h => hrc (Fin.succ_injective _ h)
  have hc : restrictDepths r.succ c.succ [c.succ] = [2] := by
    simp [restrictDepths, instantiateDepth, hne]
  have hm (k : Fin 24) :
      mapSticker (instantiateDepth r.succ c.succ) rfl (speffz (m := 2) 2 1 k) =
        speffz c.succ r.succ k := by fin_cases k <;> rfl
  have h := mapSticker_batchWord r.succ_ne_zero c.succ_ne_zero hne [c.succ] []
    (by simp) (by simp) (by simpa using c.succ_ne_zero.symm) (by simp) (sampleWord b) (speffz 2 1 i)
  have hnil : restrictDepths r.succ c.succ [] = [] := by simp [restrictDepths]
  rw [hc, hnil, Classical.choose_spec (exists_columnWire b), hm, hm] at h
  exact h.symm

noncomputable def localWire (rowFirst : Bool) (b a : EvenWires) : Equiv.Perm (Fin 24) :=
  if rowFirst then columnWire b * a.val else a.val * columnWire b

private theorem sampleRows_wire {m : ℕ} (r c : Fin m) (hrc : r ≠ c)
    (p : Fin m → EvenWires) (i : Fin 24) :
    eval permutation (sampleRows p) (speffz c.succ r.succ i) =
      speffz c.succ r.succ (localWire (decide (r < c)) (p c) (p r) i) := by
  have horder : (List.finRange m).filter (fun d => d == r || d == c) = centerPacketIndices r c := by
    rw [centerPacketIndices_eq]
    apply List.filter_congr
    intro d _
    apply Bool.eq_iff_iff.mpr
    simp [Fin.succ_inj]
  have ha (i : Fin 24) :
      eval permutation (sampleAt p r) (speffz c.succ r.succ i) = speffz c.succ r.succ ((p r).val i) :=
    (sampleWord_realizes (p r)).selected_at r.succ_ne_zero c.succ_ne_zero
      (fun h => hrc (Fin.succ_injective _ h)) i
  have hb (i : Fin 24) :
      eval permutation (sampleAt p c) (speffz c.succ r.succ i) =
        speffz c.succ r.succ (columnWire (p c) i) :=
    columnWire_action r c hrc (p c) i
  rw [sampleRows_local p r c hrc, horder]
  by_cases h : r < c <;>
    simp only [centerPacketIndices, hrc, h, ite_false, ite_true, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, eval_append, Equiv.Perm.mul_apply, ha, hb, localWire, decide_true,
      decide_false, Bool.false_eq_true]

noncomputable def localColoring (rowFirst : Bool) (q : BalancedColoring)
    (b a : EvenWires) : BalancedColoring :=
  permuteColoring (localWire rowFirst b a).symm q

theorem localColoring_eq {m : ℕ} (scramble : List (Move m)) (r c : Fin m) (hrc : r ≠ c)
    (p : Fin m → EvenWires) :
    reachableColoring c.succ r.succ (scramble ++ sampleRows p) =
      localColoring (decide (r < c)) (reachableColoring c.succ r.succ scramble) (p c) (p r) := by
  let f := localWire (decide (r < c)) (p c) (p r)
  apply Subtype.ext
  funext i
  have h := sampleRows_wire r c hrc p (f.symm i)
  change eval permutation (sampleRows p) (speffz c.succ r.succ (f.symm i)) =
    speffz c.succ r.succ (f (f.symm i)) at h
  rw [Equiv.apply_symm_apply] at h
  have he := (Equiv.symm_apply_eq _).mpr h.symm
  change faceIndex (execute (scramble ++ sampleRows p) solved (speffz c.succ r.succ i)) =
    faceIndex (execute scramble solved (speffz c.succ r.succ (f.symm i)))
  unfold execute
  rw [eval_append]
  change faceIndex (solved ((eval permutation scramble).symm
    ((eval permutation (sampleRows p)).symm (speffz c.succ r.succ i)))) = _
  rw [he]
  rfl

/-- The rare-bit table is indexed by stage, order, colors, and two permutations.
Its domain has constant size as the cube grows. -/
theorem pairBit_local_eq {m : ℕ} (stage : Fin 61) (scramble : List (Move m))
    (r c : Fin m) (hrc : r ≠ c) (b a : EvenWires) :
    pairBit stage scramble r c b a =
      rareBit stage (localColoring (decide (r < c)) (reachableColoring c.succ r.succ scramble) b a) := by
  unfold pairBit
  rw [localColoring_eq scramble r c hrc]
  simp only [pairChoices, Function.update_self, Function.update_of_ne hrc.symm]

end Rubik.Cube.Slotnet61
