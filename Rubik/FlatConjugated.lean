module

public import Rubik.FlatAsymptotics
import Mathlib.Tactic

/-! One column turn per strip and stage for the flat-cube solver. -/

@[expose] public section

namespace Rubik.Flat.Conjugated

open Finset RectangleStage

/-- A bare column turn, optionally conjugated by the specified row turn. -/
def action (a b on : Bool) (q : Orbit) : Orbit :=
  if on then row a (col b (row a q)) else col b q

def run (after : Bool) (bits : Fin 8) (q : Orbit) : Orbit :=
  action after true (bits.val.testBit 2)
    (action false false (bits.val.testBit 1) (action false false (bits.val.testBit 0) q))

/-- The three bare column turns reduce to one turn of the second column. -/
def shift (parity : Bool) (q : Orbit) : Orbit :=
  if parity then col true q else q

/-- Choose a label for the orbit state at the start of its strip. -/
def label (after : Bool) (q : Orbit) : Fin 8 :=
  ((List.finRange 8).find? fun bits => run after bits q == shift after solved).getD 0

attribute [local instance] Fintype.decidableForallFintype

theorem run_label : ∀ (after : Bool) (q : Orbit), valid q = true →
    run after (label after q) q = shift after solved := by decide

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

noncomputable def groupWord (a b : Bool) (rows : Finset I) (cols : Finset J) : List (Move I J) :=
  rowWord a rows ++ colWord b cols ++ rowWord a rows

theorem execute_groupWord (a b : Bool) (rows : Finset I) (cols : Finset J)
    (q : Board I J) (i : I) (j : J) :
    execute (groupWord a b rows cols) q i j =
      if j ∈ cols then action a b (decide (i ∈ rows)) (q i j) else q i j := by
  by_cases hi : i ∈ rows <;> by_cases hj : j ∈ cols <;> simp [groupWord, action, hi, hj]

/-- Partition the columns by the rows that should conjugate their turn.
The empty pattern turns its columns without a conjugator. -/
noncomputable def passUsing (a b : Bool) (hit : I → J → Bool) (rows : Finset I)
    (cols : Finset J) (patterns : List (Finset I)) : List (Move I J) :=
  patterns.flatMap fun r => groupWord a b r (columns hit rows cols r)

noncomputable def pass (a b : Bool) (hit : I → J → Bool) (rows : Finset I)
    (cols : Finset J) : List (Move I J) :=
  passUsing a b hit rows cols rows.powerset.toList

theorem execute_passUsing_of_covers (a b : Bool) (hit : I → J → Bool) (rows : Finset I)
    (cols : Finset J) (patterns : List (Finset I)) (hn : patterns.Nodup)
    (hcovers : ∀ j ∈ cols, pattern hit rows j ∈ patterns)
    (q : Board I J) (i : I) (j : J) :
    execute (passUsing a b hit rows cols patterns) q i j =
      if j ∈ cols then action a b (decide (i ∈ rows) && hit i j) (q i j) else q i j := by
  have h :=
    execute_unique (grid := grid) patterns
      (fun r => groupWord a b r (columns hit rows cols r))
      (fun r => decide (j ∈ columns hit rows cols r))
      (action a b (decide (i ∈ pattern hit rows j))) i j
      (by
        intro r _ state
        change execute _ state i j =
          if decide (j ∈ columns hit rows cols r) then
            action a b (decide (i ∈ pattern hit rows j)) (state i j) else state i j
        rw [execute_groupWord]
        by_cases hc : j ∈ columns hit rows cols r
        · have he := (mem_filter.mp hc).2
          subst r
          simp [hc]
        · simp [hc])
      hn
      (fun r _ r' _ h₁ h₂ =>
        ((mem_filter.mp (of_decide_eq_true h₁)).2).symm.trans
          ((mem_filter.mp (of_decide_eq_true h₂)).2)) q
  have any_col :
      patterns.any (fun r => decide (j ∈ columns hit rows cols r)) = true ↔
        j ∈ cols := by
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨r, _, hcol⟩
      exact (mem_filter.mp hcol).1
    · intro hj
      exact ⟨_, hcovers _ hj, mem_filter.mpr ⟨hj, rfl⟩⟩
  change execute (passUsing a b hit rows cols patterns) q i j = _ at h
  by_cases hi : i ∈ rows <;> cases hh : hit i j <;>
    simpa [any_col, pattern, hi, hh, grid] using h

theorem execute_passUsing (a b : Bool) (hit : I → J → Bool) (rows : Finset I)
    (cols : Finset J) (patterns : List (Finset I)) (hp : patterns.Perm rows.powerset.toList)
    (q : Board I J) (i : I) (j : J) :
    execute (passUsing a b hit rows cols patterns) q i j =
      if j ∈ cols then action a b (decide (i ∈ rows) && hit i j) (q i j) else q i j :=
  execute_passUsing_of_covers a b hit rows cols patterns
    (hp.nodup_iff.mpr rows.powerset.nodup_toList)
    (fun j _ => hp.mem_iff.mpr (mem_toList.mpr (pattern_mem_powerset _ _ j))) q i j

theorem execute_pass (a b : Bool) (hit : I → J → Bool) (rows : Finset I)
    (cols : Finset J) (q : Board I J) (i : I) (j : J) :
    execute (pass a b hit rows cols) q i j =
      if j ∈ cols then action a b (decide (i ∈ rows) && hit i j) (q i j) else q i j :=
  execute_passUsing a b hit rows cols _ (.refl _) q i j

private theorem twice_sum_powerset_card (rows : Finset I) :
    2 * (∑ r ∈ rows.powerset, r.card) = rows.card * 2 ^ rows.card := by
  classical
  have h (r : Finset I) (hr : r ∈ rows.powerset) :
      (rows \ r).card + r.card = rows.card := by
    rw [card_sdiff_of_subset (mem_powerset.mp hr)]
    exact Nat.sub_add_cancel (card_le_card (mem_powerset.mp hr))
  have reindex : (∑ r ∈ rows.powerset, (rows \ r).card) = ∑ r ∈ rows.powerset, r.card := by
    apply sum_bij (fun r _ => rows \ r)
    · intro r _
      exact mem_powerset.mpr sdiff_subset
    · intro r hr r' hr' he
      simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hr),
        Finset.sdiff_sdiff_eq_self (mem_powerset.mp hr')]
        using congrArg (fun z => rows \ z) he
    · intro r hr
      exact ⟨rows \ r, mem_powerset.mpr sdiff_subset, Finset.sdiff_sdiff_eq_self (mem_powerset.mp hr)⟩
    · intros
      rfl
  calc
    _ = ∑ r ∈ rows.powerset, ((rows \ r).card + r.card) := by rw [sum_add_distrib, reindex, two_mul]
    _ = ∑ _r ∈ rows.powerset, rows.card := sum_congr rfl h
    _ = _ := by simp [card_powerset, Nat.mul_comm]

omit [DecidableEq J] in
theorem pass_length (a b : Bool) (hit : I → J → Bool) (rows : Finset I) (cols : Finset J) :
    (pass a b hit rows cols).length = cols.card + rows.card * 2 ^ rows.card := by
  simp only [pass, passUsing, List.length_flatMap, sum_map_toList, groupWord, List.length_append,
    rowWord, colWord, List.length_map, length_toList]
  simp only [sum_add_distrib, sum_column_cards]
  have total := twice_sum_powerset_card rows
  omega

/-- Use an even number of strips, padding by an empty strip if needed.
This also cancels the net column turns on the middle row of an odd board. -/
def stripCount (m w : Nat) : Nat :=
  2 * (m / w / 2 + 1)

theorem stripCount_bounds (m w : Nat) : m / w < stripCount m w ∧ stripCount m w ≤ m / w + 2 := by
  unfold stripCount
  omega

def parity (t : Nat) : Bool := decide (t % 2 = 1)

theorem parity_succ (t : Nat) : parity (t + 1) = !parity t := by
  unfold parity
  by_cases h : t % 2 = 1 <;> simp [show ((t + 1) % 2 = 1) ↔ ¬ t % 2 = 1 by omega, h]

theorem shift_succ (t : Nat) (q : Orbit) : col true (shift (parity t) q) =
    shift (parity (t + 1)) q := by
  rw [parity_succ]
  cases parity t <;> simp [shift]

def stripLabel {m : Nat} (q : Board (Fin m) (Fin m)) (t : Nat) (i j : Fin m) : Fin 8 :=
  label (parity (t + 1)) (shift (parity t) (q i j))

def stripWordUsing {m : Nat}
    (emit : Bool → Bool → (Fin m → Fin m → Bool) → Finset (Fin m) → Finset (Fin m) →
      List (Move (Fin m) (Fin m))) (q : Board (Fin m) (Fin m)) (w t : Nat) :
    List (Move (Fin m) (Fin m)) :=
  let hit (k : Nat) (i j : Fin m) := (stripLabel q t i j).val.testBit k
  let rows := stripRows m w t
  emit false false (hit 0) rows univ ++
    emit false false (hit 1) rows univ ++
    emit (parity (t + 1)) true (hit 2) rows univ

noncomputable def stripWord {m : Nat} (q : Board (Fin m) (Fin m)) (w t : Nat) :
    List (Move (Fin m) (Fin m)) :=
  stripWordUsing pass q w t

theorem execute_strip {m : Nat} (q current : Board (Fin m) (Fin m)) (w t : Nat)
    (i j : Fin m) :
    execute (stripWord q w t) current i j =
      if i.val / w = t then run (parity (t + 1)) (stripLabel q t i j) (current i j)
      else col true (current i j) := by
  by_cases h : i.val / w = t <;>
    simp [stripWord, stripWordUsing, execute_pass, stripRows, h, run, action]

noncomputable def firstStrips {m : Nat} (q : Board (Fin m) (Fin m)) (w n : Nat) :
    List (Move (Fin m) (Fin m)) :=
  (List.range n).flatMap (stripWord q w)

theorem firstStrips_succ {m : Nat} (q : Board (Fin m) (Fin m)) (w t : Nat) :
    firstStrips q w (t + 1) = firstStrips q w t ++ stripWord q w t := by
  simp [firstStrips, List.range_succ]

private theorem prefix_effect {m : Nat} (q : Board (Fin m) (Fin m)) (w t : Nat)
    (h : ∀ i j, valid (q i j) = true) (i j : Fin m) :
    execute (firstStrips q w t) q i j =
      shift (parity t) (if i.val / w < t then solved else q i j) := by
  induction t with
  | zero => simp [firstStrips, execute, shift, parity]
  | succ t ih =>
    rw [firstStrips_succ, execute_append, execute_strip, ih]
    by_cases he : i.val / w = t
    · have validAfter : valid (shift (parity t) (q i j)) = true := by
        cases parity t <;> simp [shift, h, col_valid]
      simp only [he, ite_true, lt_self_iff_false, ite_false, Nat.lt_succ_self, stripLabel]
      exact run_label _ _ validAfter
    · have same : i.val / w < t + 1 ↔ i.val / w < t := by omega
      simp only [he, ite_false, same, shift_succ]

noncomputable def solution {m : Nat} (q : Board (Fin m) (Fin m)) (w : Nat) :
    List (Move (Fin m) (Fin m)) :=
  firstStrips q w (stripCount m w)

theorem solution_spec {m : Nat} (q : Board (Fin m) (Fin m)) (w : Nat)
    (h : ∀ i j, valid (q i j) = true) :
    execute (solution q w) q = (fun _ _ => solved) := by
  funext i j
  rw [solution, prefix_effect q w _ h]
  have hi := (Nat.div_le_div_right i.isLt.le : i.val / w ≤ m / w).trans_lt (stripCount_bounds m w).1
  rw [ite_eq_left hi]
  simp [parity, stripCount, shift]

theorem solution_length {m : Nat} (q : Board (Fin m) (Fin m)) (w : Nat) (hw : 0 < w) :
    (solution q w).length ≤ 3 * ((m / w + 2) * (m + w * 2 ^ w)) := by
  have stripCost (t : Nat) : (stripWord q w t).length ≤ 3 * (m + w * 2 ^ w) := by
    simp only [stripWord, stripWordUsing, List.length_append, pass_length, card_univ, Fintype.card_fin]
    have hcard := stripRows_card_le m w t hw
    have hmul : (stripRows m w t).card * 2 ^ (stripRows m w t).card ≤ w * 2 ^ w :=
      Nat.mul_le_mul hcard (Nat.pow_le_pow_right (by decide) hcard)
    omega
  rw [solution, firstStrips, List.length_flatMap]
  have h := List.sum_le_length_nsmul ((List.range (stripCount m w)).map fun t =>
    (stripWord q w t).length) (3 * (m + w * 2 ^ w)) (by
    intro j hj
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hj
    exact stripCost t)
  simp only [List.length_map, List.length_range, nsmul_eq_mul] at h
  calc
    _ ≤ stripCount m w * (3 * (m + w * 2 ^ w)) := h
    _ ≤ _ := by
      rw [show 3 * ((m / w + 2) * (m + w * 2 ^ w)) =
        (m / w + 2) * (3 * (m + w * 2 ^ w)) by ac_rfl]
      exact Nat.mul_le_mul_right _ (stripCount_bounds m w).2

/-- The conjugated-column construction on an even board. -/
theorem flat_reachable_solve {m : Nat} (scramble : List (Move (Fin m) (Fin m)))
    (w : Nat) (hw : 0 < w) :
    let q := execute scramble (fun _ _ => solved)
    ∃ word : List (Move (Fin m) (Fin m)), execute word q = (fun _ _ => solved) ∧
      word.length ≤ 3 * ((m / w + 2) * (m + w * 2 ^ w)) :=
  ⟨_, solution_spec _ _ (execute_valid _ _ (fun _ _ => rfl)), solution_length _ _ hw⟩

open Filter
open scoped Topology

theorem budget_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let w := stripWidth (m : ℝ)
      0 < w ∧ (((3 * ((m / w + 2) * (m + w * 2 ^ w))) : ℕ) : ℝ) ≤
        (3 / 4 + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  have small : Tendsto (fun x : ℝ => (stripWidth x : ℝ) / x) atTop (𝓝 0) := by
    have divLog : Tendsto (fun x : ℝ => lg x / x) atTop (𝓝 0) :=
      Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero
    have ht := stripWidth_div_lg_tendsto.mul divLog
    simp only [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hl : 0 < lg x := Real.logb_pos (by norm_num) hx
    field_simp [hl.ne', show x ≠ 0 by linarith]
  have tend : Tendsto (fun x : ℝ => (1 + (stripWidth x : ℝ) / x) *
        (3 * (stageCost 0 1 1 x * lg (2 * x) / (2 * x) ^ 2))) atTop (𝓝 (3 / 4 : ℝ)) := by
    convert (small.const_add 1).mul
      ((stageCost_normalized_tendsto 0 1 1 (by norm_num) (by norm_num)).const_mul 3) using 1
    norm_num
  have bounded := (tendsto_order.mp tend).2 (3 / 4 + ε) (by linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually bounded,
    tendsto_natCast_atTop_atTop.eventually stripWidth_eventually_pos,
    eventually_ge_atTop (1 : ℕ)] with m hb hw hm
  refine ⟨hw, ?_⟩
  let x : ℝ := m
  let w := stripWidth x
  have hm' : 1 ≤ x := by dsimp [x]; exact_mod_cast hm
  have hx : 0 < x := by linarith
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  have hl : 0 < lg (2 * x) := Real.logb_pos (by norm_num) (by linarith)
  have hscale : x / (w : ℝ) + 2 ≤ (1 + (w : ℝ) / x) * (x / (w : ℝ) + 1) := by
    have he : (1 + (w : ℝ) / x) * (x / (w : ℝ) + 1) =
        x / (w : ℝ) + 2 + (w : ℝ) / x := by field_simp; ring
    rw [he]
    linarith only [show 0 ≤ (w : ℝ) / x by positivity]
  have hcost : (((3 * ((m / w + 2) * (m + w * 2 ^ w))) : ℕ) : ℝ) ≤
      (1 + (w : ℝ) / x) * (3 * stageCost 0 1 1 x) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow]
    have hdiv : ((m / w : ℕ) : ℝ) ≤ x / (w : ℝ) := Nat.cast_div_le
    calc
      _ ≤ 3 * ((x / (w : ℝ) + 2) * (x + w * (2 : ℝ) ^ w)) := by gcongr
      _ ≤ 3 * (((1 + (w : ℝ) / x) * (x / (w : ℝ) + 1)) *
          (x + w * (2 : ℝ) ^ w)) := by gcongr
      _ = _ := by simp [stageCost, w]; ring
  refine hcost.trans ?_
  change _ ≤ (3 / 4 + ε) * (2 * x) ^ 2 / lg (2 * x)
  change (1 + (w : ℝ) / x) *
    (3 * (stageCost 0 1 1 x * lg (2 * x) / (2 * x) ^ 2)) < _ at hb
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc] at hb
  apply (le_div_iff₀ hl).mpr
  simpa only [mul_assoc] using ((div_lt_iff₀ (by positivity : 0 < (2 * x) ^ 2)).mp hb).le

/-- The conjugated-column algorithm has leading coefficient 3/4
for reachable even flat cubes. -/
theorem flat_asymptotic_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move (Fin m) (Fin m)),
      ∃ word : List (Move (Fin m) (Fin m)),
        execute word (execute scramble (fun _ _ => solved)) = (fun _ _ => solved) ∧
        (word.length : ℝ) ≤ (3 / 4 + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  filter_upwards [budget_eventually ε hε] with m hm
  intro scramble
  obtain ⟨word, hs, hl⟩ := flat_reachable_solve scramble _ hm.1
  exact ⟨word, hs, le_trans (by exact_mod_cast hl) hm.2⟩

end Rubik.Flat.Conjugated
