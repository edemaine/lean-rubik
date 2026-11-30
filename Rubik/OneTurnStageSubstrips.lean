module

public import Rubik.OneTurnStageSparse
public import Rubik.SlotnetFramedStage
public import Rubik.SliceWordReduce
public import Rubik.DepthProjectionComplete
import Mathlib.Tactic

/-! Compile a stage on successive sub-strips of the same row set.
The row frame absorbs earlier plain column turns, and at most three
final plain passes restore the total to one modulo four. -/

@[expose] public section

namespace Rubik.Cube.OneTurnStage

open SlotnetColumnFrame Projection

def padding (blocks : ℕ) : ℕ := (5 - blocks % 4) % 4

theorem padding_lt (blocks : ℕ) : padding blocks < 4 :=
  Nat.mod_lt _ (by decide)

theorem blocks_add_padding (blocks : ℕ) : (blocks + padding blocks) % 4 = 1 := by
  unfold padding
  omega

def framedBlocks {m : ℕ} (t : OneTurnStage) (cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (patternsFor : List (Fin (m + 1)) → List (Finset (Fin (m + 1)))) :
    ℕ → List (List (Fin (m + 1))) → List (Move m)
  | _, [] => []
  | before, rows :: rest =>
    (framedStage t before).sparseStripWord rows cols (patternsFor rows) choice ++
      framedBlocks t cols choice patternsFor (before + 1) rest

def substripWord {m : ℕ} (t : OneTurnStage) (cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (patternsFor : List (Fin (m + 1)) → List (Finset (Fin (m + 1))))
    (blocks : List (List (Fin (m + 1)))) : List (Move m) :=
  framedBlocks t cols choice patternsFor 0 blocks ++
    (List.replicate (padding blocks.length) (cols.map t.columnAt)).flatten

private theorem framedBlocks_append {m : ℕ} (t : OneTurnStage) (cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (patternsFor : List (Fin (m + 1)) → List (Finset (Fin (m + 1))))
    (before : ℕ) (pre post : List (List (Fin (m + 1)))) :
    framedBlocks t cols choice patternsFor before (pre ++ post) =
      framedBlocks t cols choice patternsFor before pre ++
        framedBlocks t cols choice patternsFor (before + pre.length) post := by
  induction pre generalizing before with
  | nil => simp [framedBlocks]
  | cons rows rest ih =>
    have hshift : before + 1 + rest.length = before + (rest.length + 1) := by omega
    simp only [List.cons_append, List.length_cons, framedBlocks, ih, hshift, List.append_assoc]

private theorem eval_replicated_word {M G : Type*} [Monoid G] (step : M → G)
    (word : List M) (n : ℕ) :
    eval step (List.replicate n word).flatten = (eval step word) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, eval_append, ih, pow_succ]

private theorem layerWord_pow_four {m : ℕ} (axis : Axis) (side : Bool) (angle : Angle)
    (cols : List (Fin (m + 1))) (hc : cols.Nodup) :
    eval permutation (layerWord axis side angle cols) ^ 4 = 1 := by
  let V := eval permutation (layerWord axis side angle cols)
  apply Equiv.ext
  intro s
  let c := coordinate axis s.val.1
  let U := permutation (axis, c, angle)
  by_cases hs : c.1 ∈ cols ∧ c.2 = side
  · have hcoord (n : ℕ) : coordinate axis ((U ^ n) s).val.1 = c := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        change coordinate axis (permutation (axis, c, angle) ((U ^ n) s)).val.1 = c
        rw [coordinate_permutation, ih]
    have hpow (n : ℕ) : (V ^ n) s = (U ^ n) s := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ' V, pow_succ' U, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        change eval permutation (layerWord axis side angle cols) ((U ^ n) s) = _
        rw [eval_layerWord _ _ _ _ hc]
        rw [hcoord, ite_eq_left hs]
    change (V ^ 4) s = s
    rw [hpow]
    have hU : U ^ 4 = 1 := permutation_pow_four _
    rw [hU, Equiv.Perm.one_apply]
  · have hp (n : ℕ) : (V ^ n) s = s := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        change eval permutation (layerWord axis side angle cols) s = _
        rw [eval_layerWord _ _ _ _ hc]
        exact ite_eq_right hs
    exact hp 4

private theorem projected_columns_pow_four {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hne : d ≠ e) (t : OneTurnStage)
    (cols : List (Fin (m + 1))) (hc : cols.Nodup) :
    eval (projectTurn (instantiateDepth d e)) (cols.map t.columnAt) ^ 4 = 1 := by
  let f := instantiateDepth d e
  let P := eval (projectTurn f) (cols.map t.columnAt)
  let V := eval permutation (cols.map t.columnAt)
  have hi := instantiateDepth_injective hd he hne
  have hpow (n : ℕ) (s : Sticker 2) :
      mapSticker f rfl ((P ^ n) s) = (V ^ n) (mapSticker f rfl s) := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have hmap := mapSticker_projectWord f rfl hi (cols.map t.columnAt) ((P ^ n) s)
      change mapSticker f rfl (P ((P ^ n) s)) = V (mapSticker f rfl ((P ^ n) s)) at hmap
      rw [hmap, ih]
  change P ^ 4 = 1
  apply Equiv.ext
  intro s
  apply mapSticker_injective f rfl hi
  rw [hpow]
  have hV : V ^ 4 = 1 :=
    layerWord_pow_four t.column.1 t.column.2.1.2 t.column.2.2 cols hc
  rw [hV]
  rfl

private theorem eval_framedBlocks_const {m : ℕ} {G : Type*} [Monoid G] (move : Move m → G)
    (t : OneTurnStage) (cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (patterns : List (Fin (m + 1)) → List (Finset (Fin (m + 1))))
    (before : ℕ) (blocks : List (List (Fin (m + 1)))) (P : G)
    (h : ∀ rows ∈ blocks, ∀ i,
      eval move ((framedStage t i).sparseStripWord rows cols (patterns rows) choice) = P) :
    eval move (framedBlocks t cols choice patterns before blocks) = P ^ blocks.length := by
  induction blocks generalizing before with
  | nil => simp [framedBlocks]
  | cons rows rest ih =>
    rw [framedBlocks, eval_append, ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      h rows List.mem_cons_self, List.length_cons, pow_succ]

private theorem projected_columns_single {m : ℕ} {d e : Fin (m + 1)}
    (hd0 : d ≠ 0) (he0 : e ≠ 0) (hne : d ≠ e)
    (t : OneTurnStage) (hshape : ReferenceShape t) (cols : List (Fin (m + 1)))
    (hc : cols.Nodup) (hc0 : 0 ∉ cols) (hd : d ∉ cols) :
    eval (projectTurn (instantiateDepth d e)) (cols.map t.columnAt) =
      if e ∈ cols then permutation t.column else 1 := by
  have hother (c : Fin (m + 1)) (hmem : c ∈ cols) (hce : c ≠ e) :
      projectTurn (instantiateDepth d e) (t.columnAt c) = 1 :=
    project_column_other (d := d) (e := e)
      (fun h => hc0 (h ▸ hmem)) (fun h => hd (h ▸ hmem)) hce t
  simpa only [OneTurnStrip.columnWord, OneTurnStrip.selectedSwitches, List.flatMap_nil,
    eval_nil, inv_one, one_mul, mul_one,
    project_column_of_depth hd0 he0 hne t hshape.columnDepth] using
    OneTurnStrip.eval_columnWord (projectTurn (instantiateDepth d e)) inverse
      (projectTurn_inverse _) (fun (_ : Unit) => []) t.columnAt (fun _ _ => false) e [] cols hc hother

/-- A partition of the row set can use sparse or dense walks on any
sub-strip. After padding, it has exactly the original projected action.
If this projection includes an active row and column, orient it with
the row first. -/
theorem substripWord_projection {m : ℕ} {d e : Fin (m + 1)}
    (hd0 : d ≠ 0) (he0 : e ≠ 0) (hne : d ≠ e)
    (t : OneTurnStage) (hchecked : t.checkReference = true)
    (hcolumn : t.column = SlotnetColumnFrame.column t.column.2.1.2 t.column.2.2)
    (hidle : eval permutation (batchWord (m := 2) [] [] t.baseline) = 1 ∧
      eval permutation (batchWord (m := 2) [] [] t.switch) = 1)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (hdir : e ∈ rows → d ∈ rows)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (patterns : List (Fin (m + 1)) → List (Finset (Fin (m + 1))))
    (blocks : List (List (Fin (m + 1)))) (hrows : blocks.flatten = rows)
    (hblock : ∀ block ∈ blocks, block.Nodup)
    (hcomplete : ∀ block ∈ blocks, ∀ col ∈ cols, columnSetting block choice col ∈ patterns block) :
    eval (projectTurn (instantiateDepth d e)) (t.substripWord cols choice patterns blocks) =
      eval (projectTurn (instantiateDepth d e)) (t.stripWord rows cols choice) := by
  let move := projectTurn (instantiateDepth d e)
  let P := eval move (cols.map t.columnAt)
  have hshape := checked_depths t hchecked
  have hP : P ^ 4 = 1 := projected_columns_pow_four hd0 he0 hne t cols hc
  have hmem (b : List (Fin (m + 1))) (hb : b ∈ blocks) {i : Fin (m + 1)} (hi : i ∈ b) :
      i ∈ rows := hrows ▸ List.mem_flatten.mpr ⟨b, hb, hi⟩
  have hcomp (b : List (Fin (m + 1))) (hb : b ∈ blocks) (i : ℕ) :
      eval move ((framedStage t i).sparseStripWord b cols (patterns b) choice) =
        eval move ((framedStage t i).stripWord b cols choice) :=
    sparseStripWord_projection hd0 he0 hne (framedStage t i) b cols hc
      (fun h => hr0 (hmem b hb h)) hc0 (fun _ h => hdis (hmem b hb h)) hidle.2
      (patterns b) choice (hcomplete b hb)
  have hplain (b : List (Fin (m + 1))) (hb : b ∈ blocks) (i : ℕ) (hd : d ∉ b) (he : e ∉ b) :
      eval move ((framedStage t i).sparseStripWord b cols (patterns b) choice) = P := by
    rw [hcomp b hb i]
    exact project_strip_no_rows_of_idle hd0 he0 hne b cols (hblock b hb) hc
      (fun h => hr0 (hmem b hb h)) hd he _ (framedStage_idle t i hidle) choice
  have htotal : P ^ (padding blocks.length + blocks.length) = P := by
    have hp := blocks_add_padding blocks.length
    have heq : padding blocks.length + blocks.length =
        1 + 4 * ((padding blocks.length + blocks.length) / 4) := by omega
    rw [heq, pow_add, pow_mul, hP, one_pow, pow_one, mul_one]
  change eval move (t.substripWord cols choice patterns blocks) = _
  rw [substripWord, eval_append, eval_replicated_word]
  change P ^ padding blocks.length * eval move (framedBlocks t cols choice patterns 0 blocks) = _
  by_cases hd : d ∈ rows
  · have hdc := hdis hd
    by_cases he : e ∈ cols
    · have her : e ∉ rows := fun h => hdis h he
      have hPV : P = permutation t.column := by
        simpa only [he, ite_true] using projected_columns_single hd0 he0 hne t hshape cols hc hc0 hdc
      have hd' : d ∈ blocks.flatten := hrows.symm ▸ hd
      obtain ⟨b, hb, hdb⟩ := List.mem_flatten.mp hd'
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hb
      have hflat : (pre.flatten ++ (b ++ post.flatten)).Nodup := by
        have hf : blocks.flatten = pre.flatten ++ (b ++ post.flatten) := by
          rw [hsplit, List.flatten_append, List.flatten_cons]
        rw [← hf, hrows]
        exact hr
      have hdpre : d ∉ pre.flatten := fun hp =>
        (List.nodup_append.mp hflat).2.2 d hp d (List.mem_append_left _ hdb) rfl
      have hdpost : d ∉ post.flatten := fun hp =>
        (List.nodup_append.mp (List.nodup_append.mp hflat).2.1).2.2 d hdb d hp rfl
      have hbpre (r : List (Fin (m + 1))) (hr' : r ∈ pre) : r ∈ blocks :=
        hsplit ▸ List.mem_append_left _ hr'
      have hbpost (r : List (Fin (m + 1))) (hr' : r ∈ post) : r ∈ blocks :=
        hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hr')
      have hpre := eval_framedBlocks_const move t cols choice patterns 0 pre P
        (fun r hr' i => hplain r (hbpre r hr') i
          (fun h => hdpre (List.mem_flatten.mpr ⟨r, hr', h⟩))
          (fun h => her (hmem r (hbpre r hr') h)))
      have hpost := eval_framedBlocks_const move t cols choice patterns (0 + pre.length + 1) post P
        (fun r hr' i => hplain r (hbpost r hr') i
          (fun h => hdpost (List.mem_flatten.mpr ⟨r, hr', h⟩))
          (fun h => her (hmem r (hbpost r hr') h)))
      have hb0 : 0 ∉ b := fun h => hr0 (hmem b hb h)
      have hbd : b.Disjoint cols := fun _ hi => hdis (hmem b hb hi)
      have hactive : eval move ((framedStage t (0 + pre.length)).sparseStripWord b cols
          (patterns b) choice) =
          P ^ pre.length * eval permutation (batchWord [1] [2] (t.word (choice e d))) *
            (P ^ pre.length)⁻¹ := by
        rw [hcomp b hb]
        rw [project_strip_active_of_shape b cols (hblock b hb) hc hb0 hc0 hbd hdb he
          _ (framedStage_shape t _ hshape) hidle.2 choice]
        rw [framedStage_reference t _ _ hchecked hcolumn, hPV, Nat.zero_add]
      rw [hsplit, framedBlocks_append, framedBlocks, eval_append, eval_append, hpre, hpost, hactive,
        project_strip_active_of_shape rows cols hr hc hr0 hc0 hdis hd he t hshape hidle.2 choice]
      have hpad : 4 ∣ padding (pre ++ b :: post).length + post.length + pre.length := by
        have hh := blocks_add_padding (pre ++ b :: post).length
        simp only [List.length_append, List.length_cons] at hh ⊢
        omega
      have hjoin := reassemble P
        (eval permutation (batchWord [1] [2] (t.word (choice e d))))
        pre.length (padding (pre ++ b :: post).length + post.length) hP hpad
      rw [pow_add P (padding (pre ++ b :: post).length) post.length] at hjoin
      simpa only [mul_assoc] using hjoin
    · have hzero := project_strip_no_columns rows cols hc hc0 hdc he t choice
      have hx := eval_framedBlocks_const move t cols choice patterns 0 blocks (1 : Equiv.Perm (Sticker 2))
        (fun r hr' i => by
          rw [hcomp r hr' i]
          exact project_strip_no_columns r cols hc hc0 hdc he _ _)
      have hPzero : P = 1 := by
        simpa only [he, ite_false] using projected_columns_single hd0 he0 hne t hshape cols hc hc0 hdc
      rw [hx, hPzero, hzero, one_pow, one_pow, mul_one]
  · have he : e ∉ rows := fun h => hd (hdir h)
    have hall := eval_framedBlocks_const move t cols choice patterns 0 blocks P
      (fun b hb i => hplain b hb i (fun h => hd (hmem b hb h)) (fun h => he (hmem b hb h)))
    rw [hall, ← pow_add, htotal]
    symm
    exact project_strip_no_rows_of_idle hd0 he0 hne rows cols hr hc hr0 hd he t hidle choice

/-- The sub-strip program can replace the ordinary stage on the whole cube. -/
theorem substripWord_action {m : ℕ} (hm : 2 ≤ m)
    (t : OneTurnStage) (hchecked : t.checkReference = true)
    (hcolumn : t.column = SlotnetColumnFrame.column t.column.2.1.2 t.column.2.2)
    (hidle : eval permutation (batchWord (m := 2) [] [] t.baseline) = 1 ∧
      eval permutation (batchWord (m := 2) [] [] t.switch) = 1)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (patterns : List (Fin (m + 1)) → List (Finset (Fin (m + 1))))
    (blocks : List (List (Fin (m + 1)))) (hrows : blocks.flatten = rows)
    (hblock : ∀ block ∈ blocks, block.Nodup)
    (hcomplete : ∀ block ∈ blocks, ∀ col ∈ cols, columnSetting block choice col ∈ patterns block) :
    eval permutation (t.substripWord cols choice patterns blocks) =
      eval permutation (t.stripWord rows cols choice) := by
  apply eval_eq_of_depth_projections hm rows
  intro d e hd he hne hdir
  exact substripWord_projection hd he hne t hchecked hcolumn hidle rows cols hr hc hr0 hc0 hdis
    hdir choice patterns blocks hrows hblock hcomplete

end Rubik.Cube.OneTurnStage
