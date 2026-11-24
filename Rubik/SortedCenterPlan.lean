module

public import Rubik.StripEmission
public import Rubik.Solver61
import Mathlib.Tactic

/-! Execute permnet61 by sorting each strip's packed column records. -/

@[expose] public section

namespace Rubik.Cube

open Cslib.Algorithms.WordRAM.RadixSort

namespace SortedCenterPlan

def height (m w t : ℕ) : ℕ := min w (m - w * t)

def rows (m w t : ℕ) : Fin (height m w t) ↪ Fin m where
  toFun a := ⟨w * t + a.val, by
    have ha := a.isLt.trans_le (min_le_right w (m - w * t))
    omega⟩
  inj' a b h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem exists_row {m w t : ℕ} (hw : 0 < w) (i : Fin m) :
    (∃ a, rows m w t a = i) ↔ i.val / w = t := by
  constructor
  · rintro ⟨a, rfl⟩
    change (w * t + a.val) / w = t
    have ha := a.isLt.trans_le (min_le_left w (m - w * t))
    rw [Nat.mul_comm w t, Nat.add_comm, Nat.add_mul_div_right _ _ hw,
      Nat.div_eq_of_lt ha, zero_add]
  · intro hi
    have hi' := Nat.div_add_mod i.val w
    rw [hi] at hi'
    have ha := Nat.mod_lt i.val hw
    refine ⟨⟨i.val % w, lt_min ha ?_⟩, Fin.ext hi'⟩
    have := i.isLt
    omega

def sortedRecords {m h : ℕ} (hit : Fin h → Fin m → Bool) : List ℕ :=
  passes (stripWordWidth m h) (stripRecords hit)

theorem sortedRecords_spec {m h : ℕ} (hit : Fin h → Fin m → Bool) :
    (sortedRecords hit).Perm (stripRecords hit) ∧ (sortedRecords hit).Pairwise (· ≤ ·) := by
  apply passes_correct
  intro v hv
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
  have hm : m < 2 ^ layoutWidth m := (layout_fits m).1.of_le (by omega)
  rw [stripRecord, stripWordWidth, Nat.pow_add]
  have hp := (Network.pack (fun i => hit i j)).isLt
  calc
    _ < ((Network.pack (fun i => hit i j)).toNat + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left j.isLt _
    _ ≤ 2 ^ h * m := Nat.mul_le_mul_right _ hp
    _ < _ := Nat.mul_lt_mul_of_pos_left hm (by positivity)

variable {M Q C : Type*} {m : ℕ} {g : Grid M Q C (Fin m) (Fin m)}

def strip (stage : RectangleStage g) (hit : Fin m → Fin m → Bool) (w t : ℕ) : List M :=
  StripEmission.emit stage (rows m w t) (sortedRecords fun a => hit (rows m w t a))

def stageWord (stage : RectangleStage g) (hit : Fin m → Fin m → Bool) (w : ℕ) : List M :=
  (List.range (m / w + 1)).flatMap (strip stage hit w)

theorem execute_stageWord (stage : RectangleStage g) (hit : Fin m → Fin m → Bool)
    (w : ℕ) (hw : 0 < w) (q : Q) (i j : Fin m) :
    g.cell (g.execute (stageWord stage hit w) q) i j =
      if hit i j then stage.action (g.cell q i j) else g.cell q i j := by
  let t := i.val / w
  have hstrip (k : ℕ) (q' : Q) : g.cell (g.execute (strip stage hit w k) q') i j =
      if t = k ∧ hit i j = true then stage.action (g.cell q' i j) else g.cell q' i j := by
    let mask := fun a => hit (rows m w k a)
    have ha : (∃ a, rows m w k a = i ∧ mask a j = true) ↔ t = k ∧ hit i j = true := by
      constructor
      · rintro ⟨a, ha, hb⟩
        exact ⟨(exists_row hw i).mp ⟨a, ha⟩, by simpa [mask, ha] using hb⟩
      · rintro ⟨hk, hb⟩
        obtain ⟨a, ha⟩ := (exists_row hw i).mpr hk
        exact ⟨a, ha, by simpa [mask, ha] using hb⟩
    rw [strip, StripEmission.execute_emit stage _ mask _ (sortedRecords_spec mask).1 q' i j, if_congr ha rfl rfl]
  have hwords (ks : List ℕ) (hn : ks.Nodup) (q' : Q) :
      g.cell (g.execute (ks.flatMap (strip stage hit w)) q') i j =
        if t ∈ ks ∧ hit i j = true then stage.action (g.cell q' i j) else g.cell q' i j := by
    induction ks generalizing q' with
    | nil => simp [g.execute_nil]
    | cons k ks ih =>
      rw [List.flatMap_cons, g.execute_append, ih (List.nodup_cons.mp hn).2, hstrip]
      by_cases hk : t = k
      · subst k
        have hnot := (List.nodup_cons.mp hn).1
        simp [hnot]
      · simp [hk]
  have ht : t ∈ List.range (m / w + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
  have hh := hwords (List.range (m / w + 1)) List.nodup_range q
  simpa only [stageWord, ht, true_and] using hh

theorem stageWord_length_le (stage : RectangleStage g) (hit : Fin m → Fin m → Bool) (w : ℕ) :
    (stageWord stage hit w).length ≤
      (m / w + 1) * (stage.columnCost * m + (stage.fixed + stage.rowCost * w) * 2 ^ w) := by
  simp only [stageWord, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (stage.columnCost * m + (stage.fixed + stage.rowCost * w) * 2 ^ w) ?_).trans (by simp)
  intro d hd
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hd
  let mask := fun a => hit (rows m w t a)
  obtain ⟨hp, hs⟩ := sortedRecords_spec mask
  refine (StripEmission.emit_sorted_length_le stage _ mask _ hp hs).trans ?_
  rw [Nat.add_comm]
  have hh : height m w t ≤ w := min_le_left _ _
  gcongr

def plan (w : ℕ) : List (RectangleStage g) → (ℕ → Fin m → Fin m → Bool) → List M
  | [], _ => []
  | stage :: stages, mask =>
    stageWord stage (mask 0) w ++ plan w stages (fun t => mask (t + 1))

theorem execute_plan (stages : List (RectangleStage g)) (w : ℕ) (hw : 0 < w)
    (mask : ℕ → Fin m → Fin m → Bool) (q : Q) (i j : Fin m) :
    g.cell (g.execute (plan w stages mask) q) i j =
      RectangleStage.executeSelected stages (fun t => mask t i j) (g.cell q i j) := by
  induction stages generalizing mask q with
  | nil => simp [plan, g.execute_nil, RectangleStage.executeSelected]
  | cons stage stages ih =>
    simp only [plan, g.execute_append, ih, execute_stageWord _ _ _ hw, RectangleStage.executeSelected]

theorem plan_length_le (stages : List (RectangleStage g)) (w : ℕ)
    (masks : ℕ → Fin m → Fin m → Bool) (fixed rowCost columnCost : ℕ)
    (hcost : ∀ s ∈ stages, s.fixed ≤ fixed ∧ s.rowCost ≤ rowCost ∧ s.columnCost ≤ columnCost) :
    (plan w stages masks).length ≤
      stages.length * ((m / w + 1) * (columnCost * m + (fixed + rowCost * w) * 2 ^ w)) := by
  induction stages generalizing masks with
  | nil => simp [plan]
  | cons stage stages ih =>
    obtain ⟨hf, hr, hc⟩ := hcost stage (by simp)
    have h₁ : (stageWord stage (masks 0) w).length ≤
        (m / w + 1) * (columnCost * m + (fixed + rowCost * w) * 2 ^ w) :=
      (stageWord_length_le stage (masks 0) w).trans (by gcongr)
    have h₂ := ih (fun t => masks (t + 1)) (fun s hs => hcost s (by simp [hs]))
    simpa only [plan, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      using Nat.add_le_add h₁ h₂

theorem preserves_exceptional {m : ℕ} (net : CertifiedSchedule) (w : ℕ)
    (mask : ℕ → Fin m → Fin m → Bool) (i : Fin m) (p : Sticker m)
    (hp : OneDepth i.succ p) (q : State m) :
    execute (plan w (net.stages m) mask) q p = q p := by
  have hcat (u v : List (Move m)) (q' : State m) :
      execute (u ++ v) q' = execute v (execute u q') :=
    (centerGrid m faceIndex).execute_append u v q'
  have hs (t : {t : StageTemplate // t ∈ net.templates}) (hit : Fin m → Fin m → Bool)
      (ts : List ℕ) (q' : State m) :
      execute (ts.flatMap (strip (net.realize m t) hit w)) q' p = q' p := by
    induction ts generalizing q' with
    | nil => rfl
    | cons a ts ih =>
      rw [List.flatMap_cons, hcat, ih]
      exact StripEmission.emit_preserves_exceptional net t _ _ i p hp q'
  have hn (ts : List {t : StageTemplate // t ∈ net.templates})
      (mask' : ℕ → Fin m → Fin m → Bool) (q' : State m) :
      execute (plan w (ts.map (net.realize m)) mask') q' p = q' p := by
    induction ts generalizing mask' q' with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons, plan, hcat, ih]
      exact hs t (mask' 0) _ q'
  exact hn _ _ _

end SortedCenterPlan

def permnet61SortedPlan {m : ℕ} (w : ℕ) (q : State m) : List (Move m) :=
  SortedCenterPlan.plan w (certified61.stages m) (cached61Mask q)

theorem permnet61SortedPlan_length {m w : ℕ} (q : State m) :
    (permnet61SortedPlan w q).length ≤
      61 * ((m / w + 1) * (2 * m + (30 + 48 * w) * 2 ^ w)) := by
  have h := SortedCenterPlan.plan_length_le (certified61.stages m) w
    (cached61Mask q) 30 48 2 (certified61.stages_cost m)
  rw [certified61.stages_length, show certified61.templates.length = 61 from physical61Templates_length] at h
  exact h

theorem permnet61SortedPlan_correct {m w : ℕ} (hw : 0 < w)
    (scramble : List (Move m)) (p : Sticker m) :
    ((∃ i : Fin m, OneDepth i.succ p) →
      execute (permnet61SortedPlan w (execute scramble solved)) (execute scramble solved) p =
        execute scramble solved p) ∧
    ((∃ (i j : Fin m) (k : Fin 24), i ≠ j ∧ speffz i.succ j.succ k = p) →
      execute (permnet61SortedPlan w (execute scramble solved)) (execute scramble solved) p = solved p) := by
  unfold permnet61SortedPlan
  rw [cached61Mask_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact SortedCenterPlan.preserves_exceptional certified61 w _ i p hi _
  · rintro ⟨i, j, k, hij, rfl⟩
    have h := SortedCenterPlan.execute_plan (certified61.stages m) w hw
      (permnet61Mask (execute scramble solved)) (execute scramble solved) i j
    rw [permnet61Mask_correct] at h
    simp only [centerGrid, hij, ite_false, Option.some.injEq] at h
    exact faceIndex_injective (congrFun h k)

end Rubik.Cube
