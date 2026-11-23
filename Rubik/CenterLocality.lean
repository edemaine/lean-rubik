module

public import Rubik.CenterOrbit
import Mathlib.Tactic

/-! Locality of the six center commutators on every even cube. -/

@[expose] public section

namespace Rubik.Cube

/-- Assign the three active depths and up to two additional depths distinct labels.
One coordinate of a sticker is always on its outward face, leaving just two
coordinates whose depths can be outside the three active depths. -/
def tagDepth {m : ℕ} (d e pivot x : Fin (m + 1)) : Fin 5 :=
  if x = 0 then 0 else if x = d then 1 else if x = e then 2 else if x = pivot then 3 else 4

@[simp] theorem tagDepth_zero {m : ℕ} (d e pivot : Fin (m + 1)) :
    tagDepth d e pivot 0 = 0 := by simp [tagDepth]

private theorem tagDepth_instantiate {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (pivot : Fin (m + 1)) (i : Fin 3) :
    tagDepth d e pivot (instantiateDepth d e i) =
      instantiateDepth (m := 4) 1 2 i := by
  fin_cases i <;> simp [instantiateDepth, tagDepth, hd, he, hde.symm]

private theorem tagDepth_spec {m : ℕ} (d e pivot x : Fin (m + 1)) :
    (tagDepth d e pivot x = 0 ↔ x = 0) ∧
    (tagDepth d e pivot x = 1 → x = d) ∧
    (tagDepth d e pivot x = 2 → x = e) := by
  unfold tagDepth
  split_ifs <;> simp_all

private theorem tagDepth_separates {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (pivot x : Fin (m + 1)) (i : Fin 3)
    (h : tagDepth d e pivot x = tagDepth d e pivot (instantiateDepth d e i)) :
    x = instantiateDepth d e i := by
  rw [tagDepth_instantiate hd he hde] at h
  have hs := tagDepth_spec d e pivot x
  fin_cases i
  · exact hs.1.mp h
  · exact hs.2.1 h
  · exact hs.2.2 h

private def freeDepths {m : ℕ} (s : Sticker m) : Fin (m + 1) × Fin (m + 1) :=
  match s.val.2.1 with
  | .x => (s.val.1.2.1.1, s.val.1.2.2.1)
  | .y => (s.val.1.1.1, s.val.1.2.2.1)
  | .z => (s.val.1.1.1, s.val.1.2.1.1)

private theorem sticker_depthsIn {m : ℕ} (s : Sticker m) :
    DepthsIn (fun x => x = 0 ∨ x = (freeDepths s).1 ∨ x = (freeDepths s).2) s := by
  intro a
  rcases s with ⟨⟨⟨x, y, z⟩, b, sign⟩, hs⟩
  change coordinate b (x, y, z) = (0, sign) at hs
  have hzero := congrArg Prod.fst hs
  cases b <;> cases a <;> simp [freeDepths, coordinate] at hzero ⊢ <;> simp [hzero]

private def recoverDepth {m : ℕ} (d e l r : Fin (m + 1)) : Fin 5 → Fin (m + 1)
  | 0 => 0
  | 1 => d
  | 2 => e
  | 3 => l
  | 4 => r

private theorem recover_tag {m : ℕ} (d e l r x : Fin (m + 1))
    (hx : x = 0 ∨ x = l ∨ x = r) : recoverDepth d e l r (tagDepth d e l x) = x := by
  unfold tagDepth
  split_ifs <;> simp_all [recoverDepth]

private theorem recover_sticker {m : ℕ} (d e l r : Fin (m + 1)) (s : Sticker m)
    (hs : DepthsIn (fun x => x = 0 ∨ x = l ∨ x = r) s) :
    mapSticker (recoverDepth d e l r) rfl
      (mapSticker (tagDepth d e l) (tagDepth_zero _ _ _) s) = s := by
  apply Subtype.ext
  have hx := recover_tag d e l r _ (hs .x)
  have hy := recover_tag d e l r _ (hs .y)
  have hz := recover_tag d e l r _ (hs .z)
  simp only [coordinate] at hx hy hz
  simp [mapSticker, mapSlot, mapPosition, mapCoord, hx, hy, hz]

private theorem centerAt_of_tag {m : ℕ} (d e pivot : Fin (m + 1)) (s : Sticker m)
    (h : centerAt 1 2 (mapSticker (tagDepth d e pivot) (tagDepth_zero _ _ _) s)) :
    centerAt d e s := by
  have hx := tagDepth_spec d e pivot s.val.1.1.1
  have hy := tagDepth_spec d e pivot s.val.1.2.1.1
  have hz := tagDepth_spec d e pivot s.val.1.2.2.1
  simp only [centerAt, mapSticker, mapSlot, mapPosition, mapCoord] at h ⊢
  rcases h with h | h | h | h | h | h
  · exact Or.inl ⟨hx.1.mp h.1, hy.2.1 h.2.1, hz.2.2 h.2.2⟩
  · exact Or.inr (Or.inl ⟨hx.1.mp h.1, hy.2.2 h.2.1, hz.2.1 h.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hy.1.mp h.1, hx.2.1 h.2.1, hz.2.2 h.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy.1.mp h.1, hx.2.2 h.2.1, hz.2.1 h.2.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz.1.mp h.1, hx.2.1 h.2.1, hy.2.2 h.2.2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hz.1.mp h.1, hx.2.2 h.2.1, hy.2.1 h.2.2⟩))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem support_check :
    ((centerCommutators (m := 4) 1 2).map fun w =>
      ((moved w).filter fun s => ¬centerAt 1 2 s).card) = [0, 0, 0, 0, 0, 0] := by
  decide

set_option maxRecDepth 4000 in
private theorem centerCommutators_reference_fixes (w : List (Move 4))
    (hw : w ∈ centerCommutators 1 2) (s : Sticker 4) (hs : ¬centerAt 1 2 s) :
    eval permutation w s = s := by
  have hc : ((moved w).filter fun p => ¬centerAt 1 2 p).card = 0 := by
    have hmem := List.mem_map_of_mem (f := fun w =>
      ((moved w).filter fun p => ¬centerAt 1 2 p).card) hw
    rw [support_check] at hmem
    simpa using hmem
  exact fixes_of_moved_filter_empty w (fun p => ¬centerAt 1 2 p) hc s hs

private theorem lift_reference_fix {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (template : List (Move 2)) (s : Sticker m)
    (href : let tag := tagDepth d e (freeDepths s).1
      let q := mapSticker tag (tagDepth_zero _ _ _) s
      eval permutation (template.map (mapMove (instantiateDepth (m := 4) 1 2))) q = q) :
    eval permutation (template.map (mapMove (instantiateDepth d e))) s = s := by
  let l := (freeDepths s).1
  let r := (freeDepths s).2
  let tag := tagDepth d e l
  let assign := instantiateDepth d e
  have hmap : (template.map (mapMove assign)).map (mapMove tag) =
      template.map (mapMove (instantiateDepth (m := 4) 1 2)) := by
    rw [List.map_map]
    congr 1
    funext t
    rcases t with ⟨axis, ⟨depth, sign⟩, angle⟩
    simp [mapMove, mapCoord, tag, assign, tagDepth_instantiate hd he hde]
  have hword := mapSticker_word tag (tagDepth_zero _ _ _) (template.map (mapMove assign))
    (fun turn hturn u hu => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hturn
      exact tagDepth_separates hd he hde l u t.2.1.1 hu) s
  rw [hmap, href] at hword
  have h := congrArg (mapSticker (recoverDepth d e l r) rfl) hword
  rw [recover_sticker d e l r _ (word_depthsIn _ _ (sticker_depthsIn s)),
    recover_sticker d e l r _ (sticker_depthsIn s)] at h
  exact h

/-- The representative commutators fix every sticker outside the specified
pair of interior depths, uniformly in the size of the even cube. -/
theorem centerCommutators_fixes_off_depths {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (w : List (Move m))
    (hw : w ∈ centerCommutators d e) (s : Sticker m) (hs : ¬centerAt d e s) :
    eval permutation w s = s := by
  obtain ⟨template, ht, rfl⟩ := List.mem_map.mp hw
  apply lift_reference_fix hd he hde
  exact centerCommutators_reference_fixes _ (List.mem_map_of_mem ht) _
    (fun h => hs (centerAt_of_tag d e (freeDepths s).1 s h))

/-- A reference word verified to fix stickers off its Speffz orbit at size ten
fixes them after instantiation at any two distinct interior depths. -/
theorem instantiate_fixes_off_orbit {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (w : List (Move 2))
    (hw : ∀ s : Sticker 4, (∀ k, speffz 1 2 k ≠ s) →
      eval permutation (w.map (mapMove (instantiateDepth 1 2))) s = s)
    (s : Sticker m) (hs : ∀ k, speffz d e k ≠ s) :
    eval permutation (w.map (mapMove (instantiateDepth d e))) s = s := by
  apply lift_reference_fix hd he hde
  apply hw
  intro k hk
  let l := (freeDepths s).1
  let r := (freeDepths s).2
  have hrecover : mapSticker (recoverDepth d e l r) rfl (speffz (m := 4) 1 2 k) =
      speffz d e k := by
    fin_cases k <;> rfl
  apply hs k
  have h := congrArg (mapSticker (recoverDepth d e l r) rfl) hk
  rw [hrecover, recover_sticker d e l r _ (sticker_depthsIn s)] at h
  exact h

end Rubik.Cube
