module

public import Rubik.FlatConjugated
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! A cyclic Gray traversal reuses the conjugating rows between columns. -/

@[expose] public section

namespace Rubik.Flat.Conjugated

open Finset RectangleStage
open scoped symmDiff

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- Reflected Gray order on the subsets of a list of distinct rows. -/
def grayPatterns : List I → List (Finset I)
  | [] => [∅]
  | r :: rs => grayPatterns rs ++ ((grayPatterns rs).reverse.map (insert r))

private theorem gray_head (rs : List I) : (grayPatterns rs).head? = some ∅ := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [grayPatterns, List.head?_append, ih]

private theorem gray_last (rs : List I) :
    (grayPatterns rs).getLast?.getD ∅ = (rs.head?.toList).toFinset := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp [grayPatterns, List.getLast?_reverse, gray_head]

private theorem mem_gray (rs : List I) (hr : rs.Nodup) (s : Finset I) :
    s ∈ grayPatterns rs ↔ s ⊆ rs.toFinset := by
  induction rs generalizing s with
  | nil => simp [grayPatterns]
  | cons r rs ih =>
    have hnodup := List.nodup_cons.mp hr
    simp only [grayPatterns, List.mem_append, List.mem_map, List.mem_reverse, ih hnodup.2,
      List.toFinset_cons]
    constructor
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact h.trans (subset_insert _ _)
      · exact insert_subset_insert r ht
    · intro h
      by_cases he : r ∈ s
      · right
        exact ⟨s.erase r, fun i hi => (mem_insert.mp (h (mem_erase.mp hi).2)).resolve_left
          (mem_erase.mp hi).1, insert_erase he⟩
      · left
        intro i hi
        exact (mem_insert.mp (h hi)).resolve_left (fun e => he (e ▸ hi))

private theorem gray_nodup (rs : List I) (hr : rs.Nodup) : (grayPatterns rs).Nodup := by
  induction rs with
  | nil => simp [grayPatterns]
  | cons r rs ih =>
    obtain ⟨fresh, htail⟩ := List.nodup_cons.mp hr
    have no_row (s : Finset I) (hs : s ∈ grayPatterns rs) : r ∉ s :=
      fun h => fresh (List.mem_toFinset.mp ((mem_gray rs htail s).1 hs h))
    rw [grayPatterns, List.nodup_append']
    refine ⟨ih htail, ?_, ?_⟩
    · have rev : (grayPatterns rs).reverse.Nodup := List.nodup_reverse.mpr (ih htail)
      refine List.Nodup.map_on (fun a ha b hb e => ?_) rev
      have h₁ := no_row a (List.mem_reverse.mp ha)
      have h₂ := no_row b (List.mem_reverse.mp hb)
      simpa only [erase_insert h₁, erase_insert h₂] using congrArg (fun s => s.erase r) e
    · intro s hs hs'
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hs'
      exact no_row _ hs (mem_insert_self _ _)

theorem gray_patterns_perm (rows : Finset I) :
    (grayPatterns rows.toList).Perm rows.powerset.toList := by
  apply (List.perm_ext_iff_of_nodup (gray_nodup _ rows.nodup_toList) rows.powerset.nodup_toList).mpr
  intro s
  simp [mem_gray, rows.nodup_toList, mem_powerset]

private theorem gray_chain (rs : List I) (hr : rs.Nodup) :
    (grayPatterns rs).IsChain (fun u v => (u ∆ v).card ≤ 1) := by
  induction rs with
  | nil => simp [grayPatterns]
  | cons r rs ih =>
    obtain ⟨fresh, hs⟩ := List.nodup_cons.mp hr
    rw [grayPatterns]
    apply (ih hs).append
    · have reverseChain : (grayPatterns rs).reverse.IsChain (fun u v => (u ∆ v).card ≤ 1) := by
        rw [List.isChain_reverse]
        exact (ih hs).imp (fun _ _ h => by simpa only [symmDiff_comm] using h)
      apply List.isChain_map_of_isChain (insert r) _ reverseChain
      intro u v h
      have eq : insert r u ∆ insert r v = (u ∆ v).erase r := by
        ext j
        by_cases hj : j = r <;> simp [mem_symmDiff, hj]
      rw [eq]
      exact card_erase_le.trans h
    · intro u hu v hv
      have hm : u ∈ grayPatterns rs := List.mem_of_mem_getLast? hu
      have hnew : r ∉ u := fun h => fresh (List.mem_toFinset.mp ((mem_gray rs hs u).mp hm h))
      have hu' : (grayPatterns rs).getLast? = some u := by simpa using hu
      have he : v = insert r u := by
        simpa [List.head?_map, List.head?_reverse, hu', eq_comm] using hv
      subst v
      have hf : u ∆ insert r u = {r} := by
        ext j
        by_cases hj : j = r <;> simp [mem_symmDiff, hj, hnew]
      simp [hf]

/-- Visit each column group, changing only the rows on which consecutive
patterns differ. Restore the empty row setting at the end. -/
def grayWalk {M : Type*} (rows cols : Finset I → List M) :
    Finset I → List (Finset I) → List M
  | previous, [] => rows previous
  | previous, next :: rest => rows (previous ∆ next) ++ cols next ++ grayWalk rows cols next rest

theorem execute_grayWalk {M Q : Type*} (play : List M → Q → Q)
    (append : ∀ u v q, play (u ++ v) q = play v (play u q))
    (rows cols : Finset I → List M)
    (toggle : ∀ l r q, play (rows (l ∆ r)) q = play (rows r) (play (rows l) q))
    (previous : Finset I) (patterns : List (Finset I)) (q : Q) :
    play (grayWalk rows cols previous patterns) q =
      play (patterns.flatMap fun r => rows r ++ cols r ++ rows r) (play (rows previous) q) := by
  induction patterns generalizing previous q with
  | nil =>
    change play (rows previous) q = play [] (play (rows previous) q)
    simpa only [List.append_nil] using append (rows previous) [] q
  | cons p ps ih =>
    simp only [grayWalk, append, toggle, List.flatMap_cons, ih]

private theorem grayWalk_length {M : Type*} (rows cols : Finset I → List M)
    (rowLength : ∀ p, (rows p).length = p.card)
    (previous : Finset I) (patterns : List (Finset I)) (h : patterns.IsChain (fun u v => (u ∆ v).card ≤ 1)) :
    (grayWalk rows cols previous patterns).length ≤
      (patterns.map fun p => (cols p).length).sum + (patterns.length - 1) +
      (previous ∆ patterns.head?.getD ∅).card + (patterns.getLast?.getD previous).card := by
  induction patterns generalizing previous with
  | nil => simp [grayWalk, rowLength]
  | cons p ps ih =>
    cases ps with
    | nil => simp [grayWalk, rowLength]; omega
    | cons r rs =>
      have step := List.isChain_cons_cons.mp h
      have bound := ih p step.2
      simp only [grayWalk, List.length_append, rowLength, List.map_cons, List.sum_cons,
        List.length_cons, List.head?_cons, Option.getD_some,
        List.getLast?_cons_cons] at bound ⊢
      cases hl : (r :: rs).getLast? with
      | none => simp at hl
      | some last =>
        simp only [hl, Option.getD_some] at bound ⊢
        omega

noncomputable def grayPass (a b : Bool) (hit : I → J → Bool) (rows : Finset I)
    (cols : Finset J) : List (Move I J) :=
  grayWalk (rowWord a) (fun r => colWord b (columns hit rows cols r)) ∅ (grayPatterns rows.toList)

omit [DecidableEq J] in
theorem grayPass_length_le (a b : Bool) (hit : I → J → Bool) (rows : Finset I)
    (cols : Finset J) :
    (grayPass a b hit rows cols).length ≤ cols.card + 2 ^ rows.card := by
  have hper := gray_patterns_perm rows
  have lengths : ((grayPatterns rows.toList).map
      fun p => (colWord (I := I) b (columns hit rows cols p)).length).sum = cols.card := by
    rw [(hper.map _).sum_eq, sum_map_toList]
    simpa only [colWord, List.length_map, length_toList] using sum_column_cards hit rows cols
  have len := hper.length_eq
  rw [length_toList, card_powerset] at len
  have last : ((grayPatterns rows.toList).getLast?.getD ∅).card ≤ 1 := by
    rw [gray_last]
    cases rows.toList.head? <;> simp
  have h := grayWalk_length (rowWord (J := J) a)
    (fun r => colWord b (columns hit rows cols r)) (by simp [rowWord])
    ∅ (grayPatterns rows.toList) (gray_chain _ rows.nodup_toList)
  rw [lengths, len, gray_head] at h
  simp only [Option.getD_some, symmDiff_self, bot_eq_empty, card_empty, add_zero] at h
  have positive : 0 < 2 ^ rows.card := by positivity
  unfold grayPass
  omega

private theorem rows_toggle (a : Bool) (u v : Finset I) (q : Board I J) :
    execute (rowWord a (u ∆ v)) q = execute (rowWord a v) (execute (rowWord a u) q) := by
  funext i j
  by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;> simp [mem_symmDiff, hu, hv]

theorem execute_grayPass (a b : Bool) (hit : I → J → Bool) (rows : Finset I)
    (cols : Finset J) (q : Board I J) :
    execute (grayPass a b hit rows cols) q = execute (pass a b hit rows cols) q := by
  rw [grayPass, execute_grayWalk execute execute_append _ _ (rows_toggle a)]
  have hnil : rowWord (J := J) a (∅ : Finset I) = [] := by simp [rowWord]
  rw [hnil, show execute [] q = q from rfl]
  funext i j
  exact (execute_passUsing a b hit rows cols _ (gray_patterns_perm rows) q i j).trans
    (execute_pass a b hit rows cols q i j).symm

/-- Use the same strip schedule with a cyclic Gray traversal within each pass. -/
noncomputable def graySolution {m : Nat} (q : Board (Fin m) (Fin m)) (w : Nat) :
    List (Move (Fin m) (Fin m)) :=
  (List.range (stripCount m w)).flatMap (stripWordUsing grayPass q w)

theorem execute_flatMap_congr {M Q A : Type*} (play : List M → Q → Q)
    (append : ∀ u v q, play (u ++ v) q = play v (play u q))
    (l : List A) (f g : A → List M) (h : ∀ a ∈ l, ∀ state, play (f a) state = play (g a) state)
    (state : Q) : play (l.flatMap f) state = play (l.flatMap g) state := by
  induction l generalizing state with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, append]
    rw [h a (List.mem_cons_self ..)]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _

theorem graySolution_spec {m : Nat} (q : Board (Fin m) (Fin m)) (w : Nat)
    (h : ∀ i j, valid (q i j) = true) :
    execute (graySolution q w) q = (fun _ _ => solved) := by
  rw [← solution_spec q w h]
  apply execute_flatMap_congr execute execute_append
  intro t _ state
  simp only [stripWord, stripWordUsing, execute_append, execute_grayPass]

theorem graySolution_length {m : Nat} (q : Board (Fin m) (Fin m)) (w : Nat) (hw : 0 < w) :
    (graySolution q w).length ≤ 3 * ((m / w + 2) * (m + 2 ^ w)) := by
  have stripCost (t : Nat) : (stripWordUsing grayPass q w t).length ≤ 3 * (m + 2 ^ w) := by
    simp only [stripWordUsing, List.length_append]
    have passCost (a b : Bool) (hit : Fin m → Fin m → Bool) :
        (grayPass a b hit (stripRows m w t) univ).length ≤ m + 2 ^ w := by
      apply (grayPass_length_le _ _ _ _ _).trans
      simp only [card_univ, Fintype.card_fin]
      gcongr
      exact stripRows_card_le m w t hw
    have h₀ := passCost false false (fun i j => (stripLabel q t i j).val.testBit 0)
    have h₁ := passCost false false (fun i j => (stripLabel q t i j).val.testBit 1)
    have h₂ := passCost (parity (t + 1)) true (fun i j => (stripLabel q t i j).val.testBit 2)
    omega
  rw [graySolution, List.length_flatMap]
  have h := List.sum_le_length_nsmul ((List.range (stripCount m w)).map fun t =>
    (stripWordUsing grayPass q w t).length) (3 * (m + 2 ^ w)) (by
    intro j hj
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hj
    exact stripCost t)
  simp only [List.length_map, List.length_range, nsmul_eq_mul] at h
  calc
    _ ≤ stripCount m w * (3 * (m + 2 ^ w)) := h
    _ ≤ _ := by
      rw [show 3 * ((m / w + 2) * (m + 2 ^ w)) =
        (m / w + 2) * (3 * (m + 2 ^ w)) by ac_rfl]
      exact Nat.mul_le_mul_right _ (stripCount_bounds m w).2

/-- The Gray-code version pays one row turn per change of the row pattern. -/
theorem flat_gray_solve {m : Nat} (scramble : List (Move (Fin m) (Fin m)))
    (w : Nat) (hw : 0 < w) :
    let q := execute scramble (fun _ _ => solved)
    ∃ word : List (Move (Fin m) (Fin m)), execute word q = (fun _ _ => solved) ∧
      word.length ≤ 3 * ((m / w + 2) * (m + 2 ^ w)) :=
  ⟨_, graySolution_spec _ _ (execute_valid _ _ (fun _ _ => rfl)), graySolution_length _ _ hw⟩

open Filter
open scoped Topology

/-- A single iterated logarithm pays for the Gray traversal. -/
noncomputable def grayWidth (x : ℝ) : Nat := ⌊lg x - lg (lg x)⌋₊

theorem grayWidth_div_lg_tendsto :
    Tendsto (fun x : ℝ => (grayWidth x : ℝ) / lg x) atTop (𝓝 1) := by
  have hl : Tendsto lg atTop atTop := Real.tendsto_logb_atTop (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' stripWidth_div_lg_tendsto
    tendsto_const_nhds ?_ ?_
  · filter_upwards [hl.eventually_gt_atTop 1] with x hx
    have hx' : 0 < lg x := zero_lt_one.trans hx
    have hlog : 0 ≤ lg (lg x) := (Real.logb_pos (by norm_num) hx).le
    apply div_le_div_of_nonneg_right _ hx'.le
    exact_mod_cast (Nat.floor_mono (show lg x - 2 * lg (lg x) ≤ lg x - lg (lg x) by linarith) :
      stripWidth x ≤ grayWidth x)
  · filter_upwards [hl.eventually_gt_atTop 1] with x hx
    have hx' : 0 < lg x := zero_lt_one.trans hx
    have hlog : 0 ≤ lg (lg x) := (Real.logb_pos (by norm_num) hx).le
    apply (div_le_one hx').mpr
    by_cases h : 0 ≤ lg x - lg (lg x)
    · exact (Nat.floor_le h).trans (by linarith)
    · rw [grayWidth, Nat.floor_eq_zero.mpr (by linarith)]
      exact_mod_cast (show 0 ≤ lg x from hx'.le)

theorem grayWidth_eventually : ∀ᶠ x : ℝ in atTop,
    0 < grayWidth x ∧ (2 : ℝ) ^ grayWidth x ≤ x / lg x := by
  have hl : Tendsto lg atTop atTop := Real.tendsto_logb_atTop (by norm_num)
  filter_upwards [stripWidth_eventually_pos, hl.eventually_gt_atTop 1, eventually_gt_atTop (1 : ℝ)]
    with x hw hx hpos
  have hlog : 0 ≤ lg (lg x) := (Real.logb_pos (by norm_num) hx).le
  have hwidth : stripWidth x ≤ grayWidth x := Nat.floor_mono (by linarith)
  have hg := hw.trans_le hwidth
  refine ⟨hg, ?_⟩
  have ht : 0 ≤ lg x - lg (lg x) := by
    by_contra! h
    exact (Nat.ne_of_gt hg) (Nat.floor_eq_zero.mpr (by linarith))
  rw [← Real.rpow_natCast]
  calc
    _ ≤ (2 : ℝ) ^ (lg x - lg (lg x)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le ht)
    _ = _ := by
      rw [Real.rpow_sub (by norm_num)]
      change (2 : ℝ) ^ Real.logb 2 x / (2 : ℝ) ^ Real.logb 2 (lg x) = x / lg x
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith : 0 < x),
        Real.rpow_logb (by norm_num) (by norm_num) (show 0 < lg x from zero_lt_one.trans hx)]

end Rubik.Flat.Conjugated
