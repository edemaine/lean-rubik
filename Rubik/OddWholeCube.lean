module

public import Rubik.OddPadding
public import Rubik.FlatOdd
import Mathlib.Tactic

/-! The whole odd cube, using the same center schedule as the even cube. -/

@[expose] public section

namespace Rubik.Cube.Odd

open Network RectangleStage Filter

def ordinaryGrid (m : ℕ) :
    Grid (Cube.Move (m + 1)) (Cube.State (m + 1)) (Option (Fin 24 → Color))
      (Fin (m + 1)) (Fin (m + 1)) :=
  let g := centerGrid (m + 1) faceIndex
  { g with cell := fun q i j => if i = Fin.last m ∨ j = Fin.last m then none else g.cell q i j }

def ordinaryStage {m : ℕ} (s : RectangleStage (centerGrid (m + 1) faceIndex))
    (h : s.action none = none) : RectangleStage (ordinaryGrid m) where
  action := s.action
  word rows cols := s.word (rows.erase (Fin.last m)) (cols.erase (Fin.last m))
  fixed := s.fixed
  rowCost := s.rowCost
  columnCost := s.columnCost
  effect rows cols q i j := by
    by_cases hs : i = Fin.last m ∨ j = Fin.last m
    · simp [ordinaryGrid, hs, h]
    · have hi : i ≠ Fin.last m := fun he => hs (.inl he)
      have hj : j ≠ Fin.last m := fun he => hs (.inr he)
      simp only [ordinaryGrid, hs, ite_false]
      simpa [Finset.mem_erase, hi, hj] using
        s.effect (rows.erase (Fin.last m)) (cols.erase (Fin.last m)) q i j
  length_le rows cols := (s.length_le _ _).trans (by
    gcongr <;> exact Finset.erase_subset _ _)

def ordinaryStages (net : CertifiedSchedule) (m : ℕ) : List (RectangleStage (ordinaryGrid m)) :=
  net.templates.attach.map fun t => ordinaryStage (net.realize (m + 1) t) rfl

theorem ordinaryStages_length (net : CertifiedSchedule) (m : ℕ) :
    (ordinaryStages net m).length = net.templates.length := by simp [ordinaryStages]

theorem ordinaryStages_cost (net : CertifiedSchedule) (m : ℕ)
    (s : RectangleStage (ordinaryGrid m)) (hs : s ∈ ordinaryStages net m) :
    s.fixed ≤ 30 ∧ s.rowCost ≤ 48 ∧ s.columnCost ≤ 2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
  exact net.stages_cost (m + 1) (net.realize (m + 1) t) (List.mem_map_of_mem (by simp))

private theorem ordinary_select (net : CertifiedSchedule) (m : ℕ)
    (scramble : List (Cube.Move (m + 1))) (i j : Fin (m + 1)) :
    ∃ mask : ℕ → Bool,
      executeSelected (ordinaryStages net m) mask
        ((ordinaryGrid m).cell (Cube.execute scramble Cube.solved) i j) =
      (ordinaryGrid m).cell Cube.solved i j := by
  have hmatch (l : List {t : StageTemplate // t ∈ net.templates}) (mask : ℕ → Bool) (q : Option (Fin 24 → Color)) :
      executeSelected (l.map fun t => ordinaryStage (net.realize (m + 1) t) rfl) mask q =
        executeSelected (l.map (net.realize (m + 1))) mask q := by
    induction l generalizing mask q with
    | nil => rfl
    | cons t ts ih =>
      simpa only [List.map_cons, executeSelected, ordinaryStage] using
        (ih (fun k => mask (k + 1)) (if mask 0 then (net.realize (m + 1) t).action q else q))
  by_cases hs : i = Fin.last m ∨ j = Fin.last m
  · refine ⟨fun _ => false, ?_⟩
    simp only [ordinaryGrid, hs, ite_true]
    generalize ordinaryStages net m = stages
    induction stages with
    | nil => rfl
    | cons t ts ih => simpa [executeSelected] using ih
  · obtain ⟨mask, hm⟩ := net.select (m + 1) scramble i j
    refine ⟨mask, ?_⟩
    simp only [ordinaryGrid, hs, ite_false, ordinaryStages]
    exact (hmatch net.templates.attach mask _).trans hm

private theorem plan_property {M Q C : Type*} {m : ℕ} {g : Grid M Q C (Fin m) (Fin m)}
    (P : List M → Prop) (hnil : P []) (happ : ∀ a b, P a → P b → P (a ++ b))
    (stages : List (RectangleStage g)) (w : ℕ) (mask : ℕ → Fin m → Fin m → Bool)
    (h : ∀ s ∈ stages, ∀ rows cols, P (s.word rows cols)) :
    P (plan w stages mask) := by
  have flat {A : Type} (l : List A) (f : A → List M) (hf : ∀ a ∈ l, P (f a)) :
      P (l.flatMap f) := by
    induction l with
    | nil => exact hnil
    | cons a l ih =>
      exact happ _ _ (hf a (by simp)) (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))
  unfold plan
  induction stages generalizing mask with
  | nil => exact hnil
  | cons s stages ih =>
    rw [planUsing]
    refine happ _ _ ?_ (ih _ fun t ht => h t (List.mem_cons_of_mem _ ht))
    unfold stageWordUsing
    apply flat
    intro j _
    unfold stripWordUsing
    apply flat
    intro rows _
    exact h s (by simp) _ _

private theorem batch_avoids_last {m : ℕ} (w : List (Cube.Move 2))
    (rows cols : List (Fin (m + 2))) (hr : Fin.last (m + 1) ∉ rows)
    (hc : Fin.last (m + 1) ∉ cols) :
    ∀ t ∈ batchWord rows cols w, t.2.1.1 ≠ Fin.last (m + 1) := by
  intro t ht
  obtain ⟨⟨a, ⟨d, b⟩, θ⟩, _, h⟩ := List.mem_flatMap.mp ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  change e ∈ depthsFor rows cols d at he
  change e ≠ Fin.last (m + 1)
  fin_cases d
  · simp [depthsFor] at he
    subst e
    exact Fin.castSucc_ne_last (0 : Fin (m + 1))
  · exact fun heq => hr (heq ▸ he)
  · exact fun heq => hc (heq ▸ he)

private theorem corrected_avoids_last {m : ℕ} (w : List (Cube.Move 2))
    (rows cols : Finset (Fin (m + 1))) (hr : Fin.last m ∉ rows) (hc : Fin.last m ∉ cols) :
    ∀ t ∈ correctedBatch rows cols w, t.2.1.1 ≠ Fin.last (m + 1) := by
  have hd (s : Finset (Fin (m + 1))) (hs : Fin.last m ∉ s) : Fin.last (m + 1) ∉ depthList s := by
    change (Fin.last m).succ ∉ depthList s
    rwa [mem_depthList]
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact batch_avoids_last w _ _ (hd rows hr) (hd cols hc) t h
  · obtain ⟨i, hi, hmove⟩ := List.mem_flatMap.mp h
    have hin : i ∈ rows := (Finset.mem_inter.mp (by simpa using hi)).1
    have hlast : Fin.last (m + 1) ∉ [i.succ] := by
      change (Fin.last m).succ ∉ [i.succ]
      simp only [List.mem_singleton]
      exact fun he => hr ((Fin.succ_injective _ he).symm ▸ hin)
    simp only [repairWord, undo, List.mem_map, List.mem_reverse] at hmove
    obtain ⟨a, ha, rfl⟩ := hmove
    have hh := batch_avoids_last w _ _ hlast hlast a ha
    rcases a with ⟨a, c, θ⟩
    cases θ <;> exact hh

private theorem ordinary_words (net : CertifiedSchedule) (m : ℕ) (w : ℕ)
    (mask : ℕ → Fin (m + 1) → Fin (m + 1) → Bool) :
    ∀ t ∈ plan w (ordinaryStages net m) mask, t.2.1.1 ≠ Fin.last (m + 1) := by
  apply plan_property (fun l : List (Cube.Move (m + 1)) => ∀ t ∈ l, t.2.1.1 ≠ Fin.last (m + 1))
    (by simp) (by
      intro a b ha hb t ht
      exact (List.mem_append.mp ht).elim (ha t) (hb t))
  intro s hs rows cols
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
  exact corrected_avoids_last t.val.word _ _ (Finset.notMem_erase _ _) (Finset.notMem_erase _ _)

def collapseMove {m : ℕ} (t : Cube.Move (m + 1)) : Move m :=
  (t.1, collapseCoord t.2.1, t.2.2)

private theorem expand_collapse_word {m : ℕ} (l : List (Cube.Move (m + 1)))
    (h : ∀ t ∈ l, t.2.1.1 ≠ Fin.last (m + 1)) : (l.map collapseMove).flatMap expandMove = l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have ht := h t (by simp)
    rw [List.map_cons, List.flatMap_cons, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    rcases t with ⟨a, ⟨d, b⟩, θ⟩
    obtain ⟨d, rfl⟩ := Fin.eq_castSucc_of_ne_last ht
    simp [collapseMove, expandMove]

private theorem collapse_local {m : ℕ} (d : Fin (m + 1)) (p : Cube.Sticker (m + 1))
    (h : Cube.DepthsIn (fun x => x = 0 ∨ x = d.castSucc ∨ x = Fin.last (m + 1)) p) :
    LocalSticker d (collapseSticker p) := by
  intro a c hc
  have ha := h a
  change c ∈ coordinate a (collapseSlot p.val).1 at hc
  rw [coordinate_collapse] at hc
  rcases hp : Cube.coordinate a p.val.1 with ⟨e, b⟩
  rw [hp] at hc ha
  change e = 0 ∨ e = d.castSucc ∨ e = Fin.last (m + 1) at ha
  rcases ha with he | he | he
  · subst e
    have hb : collapseCoord (0, b) = some ((0 : Fin (m + 1)), b) :=
      collapseCoord_cast 0 b
    rw [hb] at hc
    have hc' : c = (0, b) := by simpa [eq_comm] using hc
    simp [hc']
  · subst e
    have hc' : c = (d, b) := by simpa [eq_comm] using hc
    simp [hc']
  · subst e
    simp at hc

private theorem collapse_local_at {m : ℕ} (hm : 0 < m) (i : Fin (m + 1)) (p : Cube.Sticker (m + 1))
    (h : Cube.DepthsIn (fun x => x = 0 ∨ x = i.succ ∨ x = Fin.last (m + 1)) p) :
    ∃ d : Fin (m + 1), d ≠ 0 ∧ LocalSticker d (collapseSticker p) := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  · exact ⟨i.succ, Fin.succ_ne_zero i, collapse_local i.succ p (by exact h)⟩
  · let j : Fin m := ⟨0, hm⟩
    refine ⟨j.succ, Fin.succ_ne_zero j, collapse_local j.succ p ?_⟩
    intro a
    rcases h a with h0 | hlast | hlast
    · exact .inl h0
    · exact .inr (.inr hlast)
    · exact .inr (.inr hlast)

private theorem speffz_depths {m : ℕ} (d e : Fin (m + 1)) (k : Fin 24) :
    Cube.DepthsIn (fun x => x = 0 ∨ x = d ∨ x = e) (speffz d e k) := by
  intro a
  fin_cases k <;> cases a <;> simp [speffz, speffzFace, faceSticker, upFace, leftFace,
    frontFace, rightFace, backFace, downFace, Cube.reflect, Cube.coordinate]

private theorem ordinary_preserves {m : ℕ} (net : CertifiedSchedule) (w : ℕ)
    (mask : ℕ → Fin (m + 1) → Fin (m + 1) → Bool) (p : Cube.Sticker (m + 1))
    (hp : (∃ i : Fin (m + 1), OneDepth i.succ p) ∨
      ∃ (i j : Fin (m + 1)) (k : Fin 24), i ≠ j ∧
        (i = Fin.last m ∨ j = Fin.last m) ∧ speffz i.succ j.succ k = p) :
    ∀ q, Cube.execute (plan w (ordinaryStages net m) mask) q p = q p := by
  apply plan_property (fun l => ∀ q, Cube.execute l q p = q p)
    (fun _ => rfl) (by
      intro a b ha hb q
      have he := (centerGrid (m + 1) faceIndex).execute_append a b q
      change Cube.execute (a ++ b) q = Cube.execute b (Cube.execute a q) at he
      rw [he, hb, ha])
  intro stage hs rows cols q
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
  let r := rows.erase (Fin.last m)
  let c := cols.erase (Fin.last m)
  change Cube.execute (correctedBatch r c t.val.word) q p = q p
  rcases hp with ⟨i, hi⟩ | ⟨i, j, k, hne, hlast, rfl⟩
  · obtain ⟨s, rfl⟩ := Cube.liftOne_surjective_on i.succ p hi
    have hfix := Cube.liftOne_projectWord (Fin.succ_ne_zero i) (correctedBatch r c t.val.word) s
    rw [eval_projectCorrectedBatch _ _ _ _
      (List.all_eq_true.mp net.quiet _ t.property), Equiv.Perm.one_apply] at hfix
    exact congrArg q ((Equiv.symm_apply_eq _).mpr hfix)
  · have hnone : ¬ (i ∈ r ∧ j ∈ c) := by
      rcases hlast with rfl | rfl <;> simp [r, c]
    have he := (net.realize (m + 1) t).effect r c q i j
    rw [ite_eq_right hnone] at he
    simp only [centerGrid, hne, ite_false, Option.some.injEq] at he
    exact faceIndex_injective (congrFun he k)

/-- A finite move bound for the full odd cube. The outer and middle slices
are shared by five-by-five references, and the center grid uses the
same checked templates as the even solver. -/
theorem solve_odd (net : CertifiedSchedule) {m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (scramble : List (Move m)) :
    ∃ u : List (Move m), execute u (execute scramble solved) = solved ∧
      u.length ≤ exceptionalConstant * (m + 2) +
        net.templates.length * (((m + 1) / w + 1) * (2 * (m + 1) + (30 + 48 * w) * 2 ^ w)) := by
  classical
  obtain ⟨pre, hpre, hfinish⟩ := exceptional_preprocess scramble
  let preState := execute pre (execute scramble solved)
  have hcat : ∀ a b (q : State m), execute (a ++ b) q = execute b (execute a q) := by
    intro a b q
    unfold execute
    rw [eval_append]
    rfl
  let padded := preState ∘ collapseSticker
  let scramble' := (scramble ++ pre).flatMap expandMove
  have hreach : Cube.execute scramble' Cube.solved = padded := by
    change Cube.execute scramble' (solved ∘ collapseSticker) = padded
    rw [execute_expandWord, hcat]
  have hselect (i j : Fin (m + 1)) : ∃ mask,
      executeSelected (ordinaryStages net m) mask ((ordinaryGrid m).cell padded i j) =
        (ordinaryGrid m).cell Cube.solved i j := by
    rw [← hreach]
    exact ordinary_select net m scramble' i j
  let mask := fun k i j => (hselect i j).choose k
  let main := plan w (ordinaryStages net m) mask
  let word := main.map collapseMove
  have hword : word.flatMap expandMove = main := expand_collapse_word _ (ordinary_words net m w mask)
  refine ⟨pre ++ word, ?_, ?_⟩
  · rw [hcat]
    change execute word preState = solved
    funext s
    obtain ⟨p, rfl⟩ := collapseSticker_surjective m s
    have he := execute_expandWord word preState
    rw [hword] at he
    change execute word preState (collapseSticker p) = Cube.solved p
    have h := congrFun he p
    change Cube.execute main padded p = execute word preState (collapseSticker p) at h
    rw [← h]
    rcases sticker_covered (by omega : 0 < m + 1) p with ⟨i, hi⟩ | ⟨i, j, k, hne, rfl⟩
    · rw [ordinary_preserves net w mask p (.inl ⟨i, hi⟩)]
      obtain ⟨d, hd, hp⟩ := collapse_local_at hm i p (fun a => (hi a).imp_right Or.inl)
      exact hfinish d _ hd hp
    · by_cases hlast : i = Fin.last m ∨ j = Fin.last m
      · rw [ordinary_preserves net w mask _ (.inr ⟨i, j, k, hne, hlast, rfl⟩)]
        have hl := speffz_depths i.succ j.succ k
        rcases hlast with rfl | rfl
        · obtain ⟨d, hd, hp⟩ := collapse_local_at hm j _ (fun a => by
            rcases hl a with h0 | hlast | hj
            · exact .inl h0
            · exact .inr (.inr hlast)
            · exact .inr (.inl hj))
          exact hfinish d _ hd hp
        · exact (by
            obtain ⟨d, hd, hp⟩ := collapse_local_at hm i _ hl
            exact hfinish d _ hd hp)
      · have he : (ordinaryGrid m).cell (Cube.execute main padded) i j =
            (ordinaryGrid m).cell Cube.solved i j := by
          change (ordinaryGrid m).cell ((ordinaryGrid m).execute main padded) i j = _
          rw [execute_plan]
          exact (hselect i j).choose_spec
        simp only [ordinaryGrid, hlast, centerGrid, hne, ite_false, Option.some.injEq] at he
        exact faceIndex_injective (congrFun he k)
  · rw [List.length_append, List.length_map]
    apply Nat.add_le_add hpre
    have h := plan_length_le (ordinaryStages net m) w hw mask 30 48 2 (ordinaryStages_cost net m)
    rwa [ordinaryStages_length] at h

/-- The same leading coefficient holds for the full odd cube, with its
actual side length in the normalization. -/
theorem upper (net : CertifiedSchedule) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), execute word (execute scramble solved) = solved ∧
        (word.length : ℝ) ≤ ((net.templates.length : ℝ) / 2 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) := by
  let c := (net.templates.length : ℝ) / 2 + ε / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let δ := (ε / 2) / c
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (stageBudget_eventually net.templates.length 30 48 2 (ε / 4) (by positivity))
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (linear_negligible (2 * exceptionalConstant) (ε / 4) (by positivity))
  obtain ⟨D, hD⟩ := eventually_atTop.mp (Flat.Odd.shift_side δ hδ)
  refine eventually_atTop.mpr ⟨max 1 (max N (max K D)), ?_⟩
  intro m hm scramble
  let x : ℝ := (m + 1 : ℕ)
  let w := stripWidth x
  let budget : ℕ := net.templates.length * (((m + 1) / w + 1) *
    (2 * (m + 1) + (30 + 48 * w) * 2 ^ w))
  obtain ⟨hw, hbudget⟩ := hN (m + 1) (by omega)
  obtain ⟨word, hsolve, hlen⟩ := solve_odd net (by omega : 0 < m) hw scramble
  have hbudget' : (budget : ℝ) ≤ ((net.templates.length : ℝ) / 2 + ε / 4) * (2 * x) ^ 2 / lg (2 * x) := by
    convert hbudget using 1
    ring
  have hpre : ((exceptionalConstant * (m + 2) : ℕ) : ℝ) ≤ (ε / 4) * (2 * x) ^ 2 / lg (2 * x) := by
    calc
      _ ≤ ((exceptionalConstant * (2 * (m + 1)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by omega))
      _ = (2 * (exceptionalConstant : ℝ)) * x := by dsimp [x]; push_cast; ring
      _ ≤ _ := hK (m + 1) (by omega)
  have hfactor : c * (1 + δ) = (net.templates.length : ℝ) / 2 + ε := by
    have he : ε / 2 / c * c = ε / 2 := div_mul_cancel₀ _ hc.ne'
    change c * (1 + ε / 2 / c) = _
    rw [mul_add, mul_one, mul_comm c, he]
    dsimp [c]
    ring
  refine ⟨word, hsolve, ?_⟩
  calc
    (word.length : ℝ) ≤ ((exceptionalConstant * (m + 2) : ℕ) : ℝ) + (budget : ℝ) := by exact_mod_cast hlen
    _ ≤ (ε / 4) * (2 * x) ^ 2 / lg (2 * x) +
        ((net.templates.length : ℝ) / 2 + ε / 4) * (2 * x) ^ 2 / lg (2 * x) :=
      add_le_add hpre hbudget'
    _ = c * ((2 * x) ^ 2 / lg (2 * x)) := by dsimp [c]; ring
    _ ≤ c * ((1 + δ) * (2 * x + 1) ^ 2 / lg (2 * x + 1)) :=
      mul_le_mul_of_nonneg_left (hD (m + 1) (by omega)) hc.le
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, hfactor]; simp [x]

theorem odd_cube_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), execute word (execute scramble solved) = solved ∧
        (word.length : ℝ) ≤ (61 / 2 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) := by
  simpa [certified61, physical61Templates_length] using upper certified61 ε hε

end Rubik.Cube.Odd
