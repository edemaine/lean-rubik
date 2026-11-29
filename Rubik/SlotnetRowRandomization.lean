module

public import Rubik.OneTurnStage
public import Rubik.Exceptional
public import Rubik.BatchUndo
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.Tactic

/-! A fixed-depth row word can implement any even permutation of a center
orbit while fixing the exceptional stickers. The proof uses a generating
cycle and swap, and the conjugates of one exceptional-fixing 3-cycle. -/

@[expose] public section

namespace Rubik.Cube.SlotnetRowRandomization

open Equiv

def rowAction (word : List (Move 2)) : Perm (Sticker 2) :=
  eval permutation (batchWord [1] [] word)

def outerAction (word : List (Move 2)) : Perm (Sticker 2) :=
  eval permutation (batchWord [] [] word)

/-- The row word realizes the wire permutation and fixes the given reference stickers. -/
def Realizes (fixed : Set (Sticker 2)) (p : Perm (Fin 24)) (word : List (Move 2)) : Prop :=
  (∀ t ∈ word, t.2.1.1 ≠ 2) ∧
    (∀ i, rowAction word (speffz 2 1 i) = speffz 2 1 (p i)) ∧
    outerAction word = 1 ∧ ∀ s ∈ fixed, rowAction word s = s

private theorem rowAction_append (u v : List (Move 2)) :
    rowAction (u ++ v) = rowAction v * rowAction u := by
  simp only [rowAction, batchWord, List.flatMap_append, eval_append]

private theorem rowAction_undo (w : List (Move 2)) :
    rowAction (undo inverse w) = (rowAction w)⁻¹ :=
  eval_batchWord_undo [1] [] (by simp) (by simp) w

theorem Realizes.append {fixed : Set (Sticker 2)} {p q : Perm (Fin 24)} {u v : List (Move 2)}
    (hu : Realizes fixed p u) (hv : Realizes fixed q v) : Realizes fixed (q * p) (u ++ v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hu.1 _ h
    · exact hv.1 _ h
  · intro i
    rw [rowAction_append, Perm.mul_apply, hu.2.1, hv.2.1, Perm.mul_apply]
  · have happ : outerAction (u ++ v) = outerAction v * outerAction u := by
      simp only [outerAction, batchWord, List.flatMap_append, eval_append]
    rw [happ, hu.2.2.1, hv.2.2.1, mul_one]
  · intro s hs
    rw [rowAction_append, Perm.mul_apply, hu.2.2.2 _ hs, hv.2.2.2 _ hs]

theorem Realizes.undo {fixed : Set (Sticker 2)} {p : Perm (Fin 24)} {w : List (Move 2)}
    (h : Realizes fixed p w) : Realizes fixed p⁻¹ (Rubik.undo inverse w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Rubik.undo, List.mem_reverse, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    have hd := h.1 u hu
    rcases u with ⟨axis, layer, angle⟩
    cases angle <;> exact hd
  · intro i
    rw [rowAction_undo]
    apply (rowAction w).injective
    change rowAction w ((rowAction w).symm _) = rowAction w (speffz 2 1 (p.symm i))
    rw [Equiv.apply_symm_apply, h.2.1, Equiv.apply_symm_apply]
  · change eval permutation (batchWord [] [] (Rubik.undo inverse w)) = 1
    rw [eval_batchWord_undo [] [] (by simp) (by simp)]
    change (outerAction w)⁻¹ = 1
    rw [h.2.2.1, inv_one]
  · intro s hs
    rw [rowAction_undo]
    apply (rowAction w).injective
    change rowAction w ((rowAction w).symm s) = rowAction w s
    rw [Equiv.apply_symm_apply, h.2.2.2 _ hs]

private theorem map_selected_speffz {m : ℕ} (d e : Fin (m + 1)) (i : Fin 24) :
    mapSticker (instantiateDepth d e) rfl (speffz (m := 2) 2 1 i) = speffz e d i := by
  fin_cases i <;> rfl

/-- At any pair of distinct interior depths, the chosen row word realizes the
same permutation of the selected center orbit. -/
theorem Realizes.selected_at {fixed : Set (Sticker 2)} {p : Perm (Fin 24)} {word : List (Move 2)}
    (h : Realizes fixed p word) {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hne : d ≠ e) (i : Fin 24) :
    eval permutation (batchWord [d] [] word) (speffz e d i) = speffz e d (p i) := by
  have hrow : restrictDepths d e [d] = [1] := by
    simp [restrictDepths, instantiateDepth, hne.symm]
  have hrel := mapSticker_batchWord hd he hne [d] []
    (by simp) (by simp) (by simpa using hd.symm) (by simp)
    word (speffz 2 1 i)
  rw [hrow] at hrel
  change mapSticker (instantiateDepth d e) rfl (rowAction word (speffz 2 1 i)) = _ at hrel
  rw [h.2.1, map_selected_speffz, map_selected_speffz] at hrel
  exact hrel.symm

/-- A row word whose outer turns cancel only acts on center orbits touching
its depth. -/
theorem Realizes.other_cell_fixed {fixed : Set (Sticker 2)} {p : Perm (Fin 24)}
    {word : List (Move 2)} (h : Realizes fixed p word) {m : ℕ} {d e r : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hne : d ≠ e) (hr : r ≠ 0) (hrd : r ≠ d) (hre : r ≠ e)
    (i : Fin 24) :
    eval permutation (batchWord [r] [] word) (speffz e d i) = speffz e d i := by
  have hrow : restrictDepths d e [r] = [] := by
    simp [restrictDepths, instantiateDepth, hrd.symm, hre.symm]
  have hrel := mapSticker_batchWord hd he hne [r] []
    (by simp) (by simp) (by simpa using hr.symm) (by simp)
    word (speffz 2 1 i)
  rw [hrow] at hrel
  change mapSticker (instantiateDepth d e) rfl (outerAction word (speffz 2 1 i)) = _ at hrel
  rw [h.2.2.1, Perm.one_apply, map_selected_speffz] at hrel
  exact hrel.symm

def rowGroup (fixed : Set (Sticker 2)) : Subgroup (Perm (Fin 24)) where
  carrier := {p | ∃ w, Realizes fixed p w}
  one_mem' := ⟨[], by simp [Realizes, rowAction, outerAction, batchWord]⟩
  mul_mem' := by rintro p q ⟨u, hu⟩ ⟨v, hv⟩; exact ⟨v ++ u, hv.append hu⟩
  inv_mem' := by rintro p ⟨w, hw⟩; exact ⟨undo inverse w, hw.undo⟩

private def referenceWord (s : String) : List (Move 2) :=
  (parseReferenceWord s).getD []

private def cycleWord : List (Move 2) :=
  referenceWord "2B B 2L B' 2U' B 2R' B' F 2D' F' U 2L' U' F 2U' F' D 2R D' D 2D' D' R 2B R' F 2F F'"

private def swapWord : List (Move 2) :=
  (List.replicate 3 (referenceWord "2B R 2B R' F 2B F'")).flatten

private def cyclePerm : Perm (Fin 24) :=
  Network.wirePermutation (OneTurnStage.cycleSwaps
    [0, 12, 21, 10, 22, 11, 7, 15, 2, 19, 16, 6, 3, 18, 20, 8, 1, 23, 14, 4, 13, 5, 9, 17])

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem outerAction_eq_one (word : List (Move 2))
    (h : (moved (batchWord ([] : List (Fin 3)) [] word)).card = 0) :
    outerAction word = 1 := by
  apply Equiv.ext
  intro s
  by_contra he
  have hm := (mem_moved _ s).mpr he
  rw [Finset.card_eq_zero.mp h] at hm
  exact Finset.notMem_empty _ hm

private theorem cycleRealizes : Realizes ∅ cyclePerm cycleWord := by
  refine ⟨by decide +kernel, ?_, outerAction_eq_one _ (by decide +kernel), by simp⟩
  have h : ∀ i : Fin 24, ((rowAction cycleWord) (speffz 2 1 i)).val =
      (speffz (m := 2) 2 1 (cyclePerm i)).val := by decide +kernel
  exact fun i => Subtype.ext (h i)

private theorem swapRealizes : Realizes ∅ (Equiv.swap 4 (cyclePerm 4)) swapWord := by
  refine ⟨by decide +kernel, ?_, outerAction_eq_one _ (by decide +kernel), by simp⟩
  have h : ∀ i : Fin 24, ((rowAction swapWord) (speffz 2 1 i)).val =
      (speffz (m := 2) 2 1 (Equiv.swap 4 (cyclePerm 4) i)).val := by decide +kernel
  exact fun i => Subtype.ext (h i)

private theorem cyclePerm_isCycle : cyclePerm.IsCycle := by
  refine ⟨0, by decide +kernel, ?_⟩
  intro y _
  have hy : ∃ k : Fin 24, (cyclePerm ^ k.val) 0 = y := by
    have h : ∀ j : Fin 24, ∃ k : Fin 24, (cyclePerm ^ k.val) 0 = j := by decide +kernel
    exact h y
  obtain ⟨k, hk⟩ := hy
  exact ⟨(k.val : Int), by simpa only [zpow_natCast] using hk⟩

private theorem cyclePerm_support : cyclePerm.support = Finset.univ := by
  apply Finset.eq_univ_of_forall
  have h : ∀ i : Fin 24, cyclePerm i ≠ i := by decide +kernel
  intro i
  exact Equiv.Perm.mem_support.mpr (h i)

private theorem rowGroup_eq_top : rowGroup ∅ = ⊤ := by
  apply eq_top_iff.mpr
  rw [← Equiv.Perm.closure_cycle_adjacent_swap cyclePerm_isCycle cyclePerm_support 4]
  rw [Subgroup.closure_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact ⟨cycleWord, cycleRealizes⟩
  · exact ⟨swapWord, swapRealizes⟩

/-- Any permutation of the center orbit has a row-only word on the reference cube. -/
theorem exists_row_word (p : Perm (Fin 24)) : ∃ w, Realizes ∅ p w := by
  change p ∈ rowGroup ∅
  simp [rowGroup_eq_top]

/-- The reference stickers with at most one interior depth. -/
def exceptional : Set (Sticker 2) :=
  {s | OneDepth 1 s ∨ OneDepth 2 s}

private theorem map_liftOne {m : ℕ} (f : Fin 3 → Fin (m + 1)) (h0 : f 0 = 0)
    (d : Fin 3) (s : Sticker 1) :
    mapSticker f h0 (liftOne d s) = liftOne (f d) s := by
  have hf : f ∘ untagDepth d = untagDepth (f d) := by
    funext k
    fin_cases k
    · exact h0
    · rfl
  apply Subtype.ext
  change mapSlot (f ∘ untagDepth d) s.val = _
  rw [hf]
  rfl

/-- A row word fixing the reference exceptional stickers fixes them at
either of the two tracked depths on every cube. -/
theorem Realizes.exceptional_fixed_at {p : Perm (Fin 24)} {word : List (Move 2)}
    (h : Realizes exceptional p word) {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hne : d ≠ e) (s : Sticker m)
    (hs : OneDepth d s ∨ OneDepth e s) :
    eval permutation (batchWord [d] [] word) s = s := by
  have hrow : restrictDepths d e [d] = [1] := by
    simp [restrictDepths, instantiateDepth, hne.symm]
  have hfix (k : Fin 3) (hk : k = 1 ∨ k = 2) (ref : Sticker 1) :
      eval permutation (batchWord [d] [] word) (liftOne (instantiateDepth d e k) ref) =
        liftOne (instantiateDepth d e k) ref := by
    have hmem : liftOne k ref ∈ exceptional := by
      rcases hk with rfl | rfl
      · exact Or.inl (liftOne_depths _ _)
      · exact Or.inr (liftOne_depths _ _)
    have hrel := mapSticker_batchWord hd he hne [d] []
      (by simp) (by simp) (by simpa using hd.symm) (by simp)
      word (liftOne k ref)
    rw [hrow] at hrel
    change mapSticker (instantiateDepth d e) rfl (rowAction word (liftOne k ref)) = _ at hrel
    have hmap := map_liftOne (instantiateDepth d e) rfl k ref
    rw [h.2.2.2 _ hmem, hmap] at hrel
    exact hrel.symm
  rcases hs with hs | hs
  · obtain ⟨ref, rfl⟩ := liftOne_surjective_on d s hs
    exact hfix 1 (Or.inl rfl) ref
  · obtain ⟨ref, rfl⟩ := liftOne_surjective_on e s hs
    exact hfix 2 (Or.inr rfl) ref

private def cycleSeed : List (Move 2) :=
  let u := referenceWord "2U 2L"
  let v := referenceWord "L 2F L'"
  (List.replicate 8 (u ++ v ++ undo inverse u ++ undo inverse v)).flatten

private def seedPerm : Perm (Fin 24) := Equiv.swap 5 21 * Equiv.swap 5 9

private theorem seedRealizes : Realizes exceptional seedPerm cycleSeed := by
  refine ⟨by decide +kernel, ?_, outerAction_eq_one _ (by decide +kernel), ?_⟩
  · have h : ∀ i : Fin 24, ((rowAction cycleSeed) (speffz 2 1 i)).val =
        (speffz (m := 2) 2 1 (seedPerm i)).val := by decide +kernel
    exact fun i => Subtype.ext (h i)
  · let (s : Sticker 2) : Decidable (OneDepth 1 s ∨ OneDepth 2 s) := by
      unfold OneDepth DepthsIn
      infer_instance
    let failing := Finset.univ.filter fun s : Sticker 2 =>
      (OneDepth 1 s ∨ OneDepth 2 s) ∧ (rowAction cycleSeed s).val ≠ s.val
    have h : failing.card = 0 := by decide +kernel
    intro s hs
    by_contra he
    have hm : s ∈ failing := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hs, fun he' => he (Subtype.ext he')⟩
    rw [Finset.card_eq_zero.mp h] at hm
    exact Finset.notMem_empty _ hm

private theorem conjugate_realizes {p q : Perm (Fin 24)} {u v : List (Move 2)}
    (hu : Realizes ∅ p u) (hv : Realizes exceptional q v) :
    Realizes exceptional (p * q * p⁻¹) (undo inverse u ++ v ++ u) := by
  have hv' : Realizes ∅ q v := ⟨hv.1, hv.2.1, hv.2.2.1, by simp⟩
  have h := (hu.undo.append hv').append hu
  refine ⟨h.1, by simpa only [mul_assoc] using h.2.1, h.2.2.1, ?_⟩
  intro s hs
  have hsub : rowAction (undo inverse u) s ∈ exceptional := by
    rcases hs with hs | hs
    · exact Or.inl (word_depthsIn _ _ hs)
    · exact Or.inr (word_depthsIn _ _ hs)
  rw [rowAction_append, rowAction_append, Perm.mul_apply, Perm.mul_apply, hv.2.2.2 _ hsub,
    rowAction_undo]
  exact Equiv.apply_symm_apply _ _

/-- Every even wire permutation is realized by a row word that preserves the
reference stickers with only one interior depth. -/
theorem exists_exceptional_fixing_row_word (p : Perm (Fin 24))
    (hp : p ∈ alternatingGroup (Fin 24)) : ∃ w, Realizes exceptional p w := by
  change p ∈ rowGroup exceptional
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating] at hp
  apply (show Subgroup.closure {σ : Perm (Fin 24) | σ.IsThreeCycle} ≤ rowGroup exceptional from ?_) hp
  rw [Subgroup.closure_le]
  intro q hq
  have seedThree : seedPerm.IsThreeCycle :=
    Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hconj : IsConj seedPerm q :=
    Equiv.Perm.isConj_iff_cycleType_eq.mpr (seedThree.cycleType.trans hq.cycleType.symm)
  obtain ⟨r, hr⟩ := isConj_iff.mp hconj
  obtain ⟨w, hw⟩ := exists_row_word r
  exact ⟨undo inverse w ++ cycleSeed ++ w, hr ▸ conjugate_realizes hw seedRealizes⟩

end Rubik.Cube.SlotnetRowRandomization
