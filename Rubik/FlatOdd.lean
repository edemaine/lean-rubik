module

public import Rubik.FlatAsymptotics
import Mathlib.Tactic

/-! Extend the flat solver to a board with a middle row and column. -/

@[expose] public section

namespace Rubik.Flat.Odd

open Finset

/-- `none` is the central coordinate, fixed by reflection. -/
abbrev Coord (m : ℕ) := Option (Fin m × Bool)

def reflect {m : ℕ} : Coord m → Coord m
  | none => none
  | some (i, side) => some (i, !side)

@[simp] theorem reflect_none {m : ℕ} : reflect (none : Coord m) = none := rfl

@[simp] theorem reflect_reflect {m : ℕ} (i : Coord m) : reflect (reflect i) = i := by
  rcases i with _ | ⟨a, b⟩ <;> simp [reflect]

abbrev State (m : ℕ) := Coord m → Coord m → Bool

inductive Move (m : ℕ) where
  | row (i : Coord m)
  | col (j : Coord m)
  | face

def applyMove {m : ℕ} (turn : Move m) (q : State m) : State m :=
  match turn with
  | .row r => fun i j => if i = r then !(q i (reflect j)) else q i j
  | .col c => fun i j => if j = c then !(q (reflect i) j) else q i j
  | .face => fun i j => q (reflect i) (reflect j)

def execute {m : ℕ} (word : List (Move m)) (q : State m) : State m :=
  word.foldl (fun s turn => applyMove turn s) q

@[simp] theorem execute_append {m : ℕ} (u v : List (Move m)) (q : State m) :
    execute (u ++ v) q = execute v (execute u q) := List.foldl_append

def inner {m : ℕ} (q : State m) : Board (Fin m) (Fin m) := fun i j =>
  ofColor fun a b => q (some (i, a)) (some (j, b))

def liftMove {m : ℕ} : Flat.Move (Fin m) (Fin m) → Move m
  | .row i s => .row (some (i, s))
  | .col j s => .col (some (j, s))
  | .face => .face

def projectMove {m : ℕ} : Move m → List (Flat.Move (Fin m) (Fin m))
  | .row (some (i, s)) => [.row i s]
  | .col (some (j, s)) => [.col j s]
  | .row none | .col none => []
  | .face => [.face]

private theorem project_applyMove {m : ℕ} (turn : Move m) (q : State m) :
    inner (applyMove turn q) = Flat.execute (projectMove turn) (inner q) := by
  funext i j
  rcases turn with ⟨_ | ⟨r, s⟩⟩ | ⟨_ | ⟨c, s⟩⟩ | _
  · simp [inner, applyMove, projectMove, Flat.execute]
  · by_cases hi : i = r <;> cases s <;>
      simp [inner, applyMove, projectMove, Flat.execute, Flat.applyMove, row, color, ofColor, reflect, hi]
  · simp [inner, applyMove, projectMove, Flat.execute]
  · by_cases hj : j = c <;> cases s <;>
      simp [inner, applyMove, projectMove, Flat.execute, Flat.applyMove, col, color, ofColor, reflect, hj]
  · rfl

theorem inner_execute {m : ℕ} (word : List (Move m)) (q : State m) :
    inner (execute word q) = Flat.execute (word.flatMap projectMove) (inner q) := by
  induction word generalizing q with
  | nil => rfl
  | cons t ts ih =>
    change inner (execute ts (applyMove t q)) = _
    rw [ih, project_applyMove, List.flatMap_cons, Flat.execute_append]

private theorem execute_lift {m : ℕ} (word : List (Flat.Move (Fin m) (Fin m))) (q : State m) :
    inner (execute (word.map liftMove) q) = Flat.execute word (inner q) := by
  rw [inner_execute]
  congr 1
  induction word with
  | nil => rfl
  | cons t ts ih =>
    have ht : projectMove (liftMove t) = [t] := by cases t <;> rfl
    simp [ht, ih]

private theorem run_rows {m : ℕ} (rows : List (Coord m)) (hn : rows.Nodup)
    (q : State m) (i j : Coord m) :
    execute (rows.map Move.row) q i j = if i ∈ rows then !(q i (reflect j)) else q i j := by
  induction rows generalizing q with
  | nil => simp [execute]
  | cons r rs ih =>
    change execute (rs.map Move.row) (applyMove (.row r) q) i j = _
    rw [ih (List.nodup_cons.mp hn).2]
    by_cases hr : i = r
    · subst i
      simp [applyMove, (List.nodup_cons.mp hn).1]
    · simp [applyMove, hr]

private theorem run_cols {m : ℕ} (cols : List (Coord m)) (hn : cols.Nodup)
    (q : State m) (i j : Coord m) :
    execute (cols.map Move.col) q i j = if j ∈ cols then !(q (reflect i) j) else q i j := by
  induction cols generalizing q with
  | nil => simp [execute]
  | cons c cs ih =>
    change execute (cs.map Move.col) (applyMove (.col c) q) i j = _
    rw [ih (List.nodup_cons.mp hn).2]
    by_cases hc : j = c
    · subst j
      simp [applyMove, (List.nodup_cons.mp hn).1]
    · simp [applyMove, hc]

private theorem lift_rowWord {m : ℕ} (s : Bool) (rows : Finset (Fin m))
    (q : State m) (i j : Coord m) :
    execute ((Flat.rowWord (J := Fin m) s rows).map liftMove) q i j =
      if ∃ r ∈ rows, i = some (r, s) then !(q i (reflect j)) else q i j := by
  let tags := rows.toList.map fun r => (some (r, s) : Coord m)
  have hn : tags.Nodup := rows.nodup_toList.map (by intro a b h; simpa using h)
  have he : (Flat.rowWord (J := Fin m) s rows).map liftMove = tags.map Move.row := by
    simp [Flat.rowWord, tags, List.map_map, Function.comp_def, liftMove]
  rw [he, run_rows _ hn]
  simp [tags, List.mem_map, eq_comm]

private theorem lift_colWord {m : ℕ} (s : Bool) (cols : Finset (Fin m))
    (q : State m) (i j : Coord m) :
    execute ((Flat.colWord (I := Fin m) s cols).map liftMove) q i j =
      if ∃ c ∈ cols, j = some (c, s) then !(q (reflect i) j) else q i j := by
  let tags := cols.toList.map fun c => (some (c, s) : Coord m)
  have hn : tags.Nodup := cols.nodup_toList.map (by intro a b h; simpa using h)
  have he : (Flat.colWord (I := Fin m) s cols).map liftMove = tags.map Move.col := by
    simp [Flat.colWord, tags, List.map_map, Function.comp_def, liftMove]
  rw [he, run_cols _ hn]
  simp [tags, List.mem_map, eq_comm]

def grid (m : ℕ) : Grid (Move m) (State m) Orbit (Fin m) (Fin m) where
  execute := execute
  execute_nil _ := rfl
  execute_append := execute_append
  cell := inner

noncomputable def rectangleStage (m : ℕ) (s : Fin 3) : RectangleStage (grid m) where
  action := stage s
  word rows cols := (Flat.rectangleWord s rows cols).map liftMove
  fixed := 0
  rowCost := 2
  columnCost := 2
  effect rows cols q i j := by
    change inner (execute ((Flat.rectangleWord s rows cols).map liftMove) q) i j = _
    rw [execute_lift]
    exact Flat.execute_rectangleWord s rows cols (inner q) i j
  length_le rows cols := by simp [Flat.rectangleWord_length]

private theorem rectangle_preserves_cross {m : ℕ} (s : Fin 3) (rows cols : Finset (Fin m))
    (q : State m) (i j : Coord m) (h : i = none ∨ j = none) :
    execute ((rectangleStage m s).word rows cols) q i j = q i j := by
  have hc (c : Coord m) (s : Bool) :
      (∃ a ∈ cols, c = some (a, s)) ∨ ¬ (∃ a ∈ cols, c = some (a, s)) := Classical.em _
  have hr (r : Coord m) : (∃ a ∈ rows, r = some (a, false)) ∨
      ¬ (∃ a ∈ rows, r = some (a, false)) := Classical.em _
  rcases h with rfl | rfl
  · rcases hc j false with h₀ | h₀ <;> rcases hc j true with h₁ | h₁ <;>
      fin_cases s <;> simp [rectangleStage, Flat.rectangleWord, lift_rowWord, lift_colWord, h₀, h₁]
  · rcases hr i with h₀ | h₀ <;> fin_cases s <;>
      simp [rectangleStage, Flat.rectangleWord, lift_rowWord, lift_colWord, h₀]

private theorem run_grouped_fixes {m : ℕ} {K : Type*} (keys : List K) (words : K → List (Move m))
    (i j : Coord m) (h : ∀ k ∈ keys, ∀ q : State m, execute (words k) q i j = q i j)
    (q : State m) : execute (keys.flatMap words) q i j = q i j := by
  induction keys generalizing q with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons, execute_append, ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), h k (by simp)]

private theorem stage_preserves_cross {m : ℕ} (s : Fin 3) (w : ℕ) (hit : Fin m → Fin m → Bool)
    (q : State m) (i j : Coord m) (h : i = none ∨ j = none) :
    execute ((rectangleStage m s).stageWord hit w) q i j = q i j := by
  simp only [RectangleStage.stageWord, RectangleStage.stageWordUsing, RectangleStage.stripWordUsing]
  apply run_grouped_fixes
  intro _ _ q
  apply run_grouped_fixes
  intro _ _ q
  apply rectangle_preserves_cross _ _ _ _ _ _ h

noncomputable def crossPrep {m : ℕ} (q : State m) : List (Move m) :=
  let pivot : List (Move m) := if q none none then [.row none] else []
  let p := execute pivot q
  let rows := (univ : Finset (Fin m × Bool)).filter (fun a => p (some a) none = true)
  let cols := (univ : Finset (Fin m × Bool)).filter (fun a => p none (some a) = true)
  pivot ++ (rows.toList.map fun a => .row (some a)) ++ (cols.toList.map fun a => .col (some a))

theorem crossPrep_spec {m : ℕ} (q : State m) :
    (crossPrep q).length ≤ 4 * m + 1 ∧
      ∀ i j, i = none ∨ j = none → execute (crossPrep q) q i j = false := by
  classical
  let pivot : List (Move m) := if q none none then [.row none] else []
  let p := execute pivot q
  let rows := (univ : Finset (Fin m × Bool)).filter (fun a => p (some a) none = true)
  let cols := (univ : Finset (Fin m × Bool)).filter (fun a => p none (some a) = true)
  let rs := rows.toList.map (fun a => (some a : Coord m))
  let cs := cols.toList.map (fun a => (some a : Coord m))
  have he : crossPrep q = pivot ++ rs.map Move.row ++ cs.map Move.col := by
    simp [crossPrep, pivot, p, rs, cs, rows, cols, List.map_map, Function.comp_def]
  have hrs : rs.Nodup := rows.nodup_toList.map (Option.some_injective _)
  have hcs : cs.Nodup := cols.nodup_toList.map (Option.some_injective _)
  have hr : ∀ i, i ∈ rs ↔ ∃ a, some a = i ∧ p i none = true := by
    intro i
    constructor
    · intro hi
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
      exact ⟨a, rfl, (mem_filter.mp (mem_toList.mp ha)).2⟩
    · rintro ⟨a, rfl, ha⟩
      exact List.mem_map.mpr ⟨a, mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, ha⟩), rfl⟩
  have hc : ∀ j, j ∈ cs ↔ ∃ a, some a = j ∧ p none j = true := by
    intro j
    constructor
    · intro hj
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
      exact ⟨a, rfl, (mem_filter.mp (mem_toList.mp ha)).2⟩
    · rintro ⟨a, rfl, ha⟩
      exact List.mem_map.mpr ⟨a, mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, ha⟩), rfl⟩
  rw [he]
  constructor
  · have h₀ : pivot.length ≤ 1 := by cases h : q none none <;> simp [pivot, h]
    have h₁ := rows.card_le_univ
    have h₂ := cols.card_le_univ
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h₁ h₂
    simp only [List.length_append, List.length_map, rs, cs, Finset.length_toList]
    omega
  · intro i j hij
    rw [execute_append, execute_append, run_cols _ hcs]
    have hmid : p none none = false := by
      cases h : q none none <;> simp [p, pivot, h, execute, applyMove]
    rcases hij with rfl | rfl
    · have hn : none ∉ rs := by simp [hr]
      simp only [reflect_none, run_rows _ hrs, hn, hc]
      cases j with
      | none => simpa using hmid
      | some j =>
        change (if ∃ a, some a = some j ∧ p none (some j) = true then !(p none (some j))
          else p none (some j)) = false
        cases p none (some j) <;> simp
    · have hn : none ∉ cs := by simp [hc]
      simp only [reflect_none, run_rows _ hrs, hn, hr]
      cases i with
      | none => simpa using hmid
      | some i =>
        change (if ∃ a, some a = some i ∧ p (some i) none = true then !(p (some i) none)
          else p (some i) none) = false
        cases p (some i) none <;> simp

/-- Solve a reachable odd flat board with at most one preparatory turn for
each sticker position on its central cross. -/
theorem flat_odd_solve {m w : ℕ} (hw : 0 < w) (scramble : List (Move m)) :
    ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
      word.length ≤ 4 * m + 1 + 3 * ((m / w + 1) * (2 * m + 2 * w * 2 ^ w)) := by
  let q := execute scramble (fun _ _ => false)
  let pre := crossPrep q
  let p := execute pre q
  let flags (s : Fin 3) (i j : Fin m) := selected s (inner p i j)
  let block (s : Fin 3) := (rectangleStage m s).stageWord (flags s) w
  have hvalid (i j : Fin m) : valid (inner p i j) = true := by
    have he : p = execute (scramble ++ pre) (fun _ _ => false) := (execute_append _ _ _).symm
    rw [he, inner_execute]
    exact Flat.execute_valid _ _ (fun _ _ => rfl) i j
  have hsolve (i j : Fin m) : inner (execute (block 2) (execute (block 1) (execute (block 0) p))) i j =
      Flat.solved := by
    change (grid m).cell ((grid m).execute (block 2) ((grid m).execute (block 1)
      ((grid m).execute (block 0) p))) i j = _
    simp only [block, RectangleStage.execute_stageWord]
    change optional 2 _ (optional 1 _ (optional 0 _ (inner p i j))) = Flat.solved
    exact stages_solve _ (hvalid i j)
  have hlength (s : Fin 3) : (block s).length ≤ (m / w + 1) * (2 * m + 2 * w * 2 ^ w) := by
    simpa [block, rectangleStage] using (rectangleStage m s).stageWord_length_le (flags s) w hw
  refine ⟨pre ++ block 0 ++ block 1 ++ block 2, ?_, ?_⟩
  · change execute _ q = _
    simp only [execute_append]
    funext i j
    by_cases hc : i = none ∨ j = none
    · rw [stage_preserves_cross _ _ _ _ _ _ hc, stage_preserves_cross _ _ _ _ _ _ hc,
        stage_preserves_cross _ _ _ _ _ _ hc]
      exact (crossPrep_spec q).2 i j hc
    · cases i with
      | none => exact (hc (Or.inl rfl)).elim
      | some i =>
        cases j with
        | none => exact (hc (Or.inr rfl)).elim
        | some j =>
          have he := congrArg (fun o => color o i.2 j.2) (hsolve i.1 j.1)
          rcases i with ⟨i, a⟩
          rcases j with ⟨j, b⟩
          cases a <;> cases b <;> exact he
  · have hp : pre.length ≤ 4 * m + 1 := (crossPrep_spec q).1
    have h₀ := hlength 0
    have h₁ := hlength 1
    have h₂ := hlength 2
    simp only [List.length_append]
    omega

open Filter
open scoped Topology

private theorem side_tendsto : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop :=
  ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_id).comp
    tendsto_natCast_atTop_atTop

private theorem cross_negligible (η : ℝ) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, 4 * (m : ℝ) + 1 ≤ η * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  have hg : Tendsto (fun x : ℝ => lg x / x) atTop (𝓝 0) :=
    Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero
  have hsmall := (tendsto_order.mp hg).2 (η / 3) (by linarith)
  filter_upwards [side_tendsto.eventually hsmall, eventually_ge_atTop (1 : ℕ)] with m h hm
  let n := 2 * (m : ℝ)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : 1 < n := by dsimp [n]; linarith
  have hlog : 0 < lg n := Real.logb_pos (by norm_num) hn
  change lg n / n < η / 3 at h
  have hle : 3 * lg n ≤ η * n := by
    have ht := (div_lt_iff₀ (by linarith : 0 < n)).mp h
    linarith
  apply (le_div_iff₀ hlog).mpr
  change (4 * (m : ℝ) + 1) * lg n ≤ η * n ^ 2
  calc
    _ ≤ (3 * n) * lg n := mul_le_mul_of_nonneg_right (by dsimp [n]; linarith) hlog.le
    _ = n * (3 * lg n) := by ring
    _ ≤ n * (η * n) := mul_le_mul_of_nonneg_left hle (by linarith)
    _ = _ := by ring

private theorem shift_side (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) ≤
        (1 + δ) * (2 * (m : ℝ) + 1) ^ 2 / lg (2 * (m : ℝ) + 1) := by
  have hlog := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp side_tendsto
  filter_upwards [tendsto_atTop.mp hlog (1 / δ), eventually_ge_atTop (1 : ℕ)] with m hm hm'
  let n := 2 * (m : ℝ)
  have hm'' : (1 : ℝ) ≤ m := by exact_mod_cast hm'
  have hn : 1 < n := by dsimp [n]; linarith
  have hden : 0 < lg n := Real.logb_pos (by norm_num) hn
  have hden' : 0 < lg (n + 1) := Real.logb_pos (by norm_num) (by linarith)
  change 1 / δ ≤ lg n at hm
  have hδlg := (div_le_iff₀ hδ).mp hm
  have hlog' : lg (n + 1) ≤ (1 + δ) * lg n := by
    calc
      _ ≤ lg (2 * n) := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      _ = 1 + lg n := by
        unfold lg
        rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
      _ ≤ _ := by linarith only [hδlg]
  change n ^ 2 / lg n ≤ (1 + δ) * (n + 1) ^ 2 / lg (n + 1)
  apply (div_le_div_iff₀ hden hden').mpr
  calc
    _ ≤ n ^ 2 * ((1 + δ) * lg n) := mul_le_mul_of_nonneg_left hlog' (sq_nonneg _)
    _ ≤ (n + 1) ^ 2 * ((1 + δ) * lg n) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

/-- The same leading coefficient of `1.5` holds for odd flat cubes. -/
theorem flat_odd_asymptotic_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
        (word.length : ℝ) ≤ (3 / 2 + ε) * (2 * (m : ℝ) + 1) ^ 2 / lg (2 * (m : ℝ) + 1) := by
  let c : ℝ := 3 / 2 + ε / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let δ := (ε / 2) / c
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [flat_budget_eventually (ε / 4) (by positivity),
    cross_negligible (ε / 4) (by positivity), shift_side δ hδ] with m hm hcross hshift
  intro scramble
  obtain ⟨word, hsolve, hlength⟩ := flat_odd_solve hm.1 scramble
  refine ⟨word, hsolve, ?_⟩
  let n := 2 * (m : ℝ)
  let w := stripWidth (m : ℝ)
  let budget : ℕ := 3 * ((m / w + 1) * (2 * m + 2 * w * 2 ^ w))
  have hlength' : (word.length : ℝ) ≤ (4 * (m : ℝ) + 1) + (budget : ℝ) := by
    exact_mod_cast hlength
  have hbudget : (budget : ℝ) ≤ (3 / 2 + ε / 4) * n ^ 2 / lg n := hm.2
  have hfactor : c * (1 + δ) = 3 / 2 + ε := by
    have hmul : ε / 2 / c * c = ε / 2 := div_mul_cancel₀ _ hc.ne'
    change c * (1 + ε / 2 / c) = _
    rw [mul_add, mul_one, mul_comm c, hmul]
    dsimp [c]
    ring
  calc
    _ ≤ (4 * (m : ℝ) + 1) + (budget : ℝ) := hlength'
    _ ≤ (ε / 4) * n ^ 2 / lg n + (3 / 2 + ε / 4) * n ^ 2 / lg n := add_le_add hcross hbudget
    _ = c * (n ^ 2 / lg n) := by dsimp [c]; ring
    _ ≤ c * ((1 + δ) * (n + 1) ^ 2 / lg (n + 1)) := mul_le_mul_of_nonneg_left hshift hc.le
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, hfactor]

end Rubik.Flat.Odd
