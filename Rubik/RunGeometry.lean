module

public import Rubik.RunTurnsRAM
import Mathlib.Tactic

/-! Identify the encoded run output with the geometric batch word. -/

@[expose] public section

namespace Rubik.Cube

open StripEmission

private theorem range_val (h : ℕ) : (List.finRange h).map Fin.val = List.range h := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.finRange]

private theorem rows_sorted {m h : ℕ} (rows : Fin h ↪ Fin m) (b mask : ℕ)
    (hb : ∀ a, (rows a).val = b + a.val) :
    (maskRows rows mask).sort = ((List.finRange h).filter fun a => mask.testBit a.val).map rows := by
  let base := (List.finRange h).filter fun a => mask.testBit a.val
  let vals := base.map rows
  have hset : vals.toFinset = maskRows rows mask := by
    ext i
    simp [vals, base, mem_maskRows, and_comm]
  have hn : vals.Nodup := ((List.nodup_finRange h).filter _).map rows.injective
  have ht : (List.finRange h).Pairwise (fun x y => x.val ≤ y.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa [List.finRange] using hij.le
  have hp : vals.Pairwise (· ≤ ·) := by
    apply List.pairwise_map.mpr
    apply (ht.filter _).imp
    intro x y hxy
    change (rows x).val ≤ (rows y).val
    rw [hb, hb]
    omega
  rw [← hset]
  exact (List.toFinset_sort _ hn).mpr hp

theorem encode_rowWord {m h : ℕ} (rows : Fin h ↪ Fin m) (b mask : ℕ)
    (hb : ∀ a, (rows a).val = b + a.val) (a : Axis) (side : Bool) (θ : Angle) :
    (layerWord a side θ (depthList (maskRows rows mask))).map ColumnTurnsRAM.encodeMove =
      RowTurnsRAM.turns b (ColumnTurnsRAM.turnTag a side θ) mask h := by
  unfold depthList RowTurnsRAM.turns layerWord
  rw [rows_sorted rows b mask hb, ← range_val h, List.filter_map]
  simp only [List.map_map]
  apply List.map_congr_left
  intro i _
  change 18 * ((rows i).val + 1) + _ = RowTurnsRAM.packedRow b _ i.val
  rw [hb]
  rfl

theorem run_records_sublist (m : ℕ) {l : List ℕ} {r : Run} (hr : r ∈ runs m l) :
    r.records.Sublist l := by
  have h (rs : List Run) (hr : r ∈ rs) : r.records.Sublist (rs.flatMap Run.records) := by
    induction rs with
    | nil => simp at hr
    | cons a as ih =>
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp hr with rfl | ha
      · exact List.sublist_append_left _ _
      · exact (ih ha).trans (List.sublist_append_right _ _)
  simpa only [runs_flatten] using h _ hr

theorem encode_runColumns {m : ℕ} {l : List ℕ} (hm : 0 < m) (hs : l.Pairwise (· < ·))
    {r : Run} (hr : r ∈ runs m l) (a : Axis) (side : Bool) (θ : Angle) :
    (layerWord a side θ (depthList (r.columns m))).map ColumnTurnsRAM.encodeMove =
      r.records.map (ColumnTurnsRAM.encodeColumn m (ColumnTurnsRAM.turnTag a side θ)) := by
  let cols := r.records.map fun k => (⟨k % m, Nat.mod_lt _ hm⟩ : Fin m)
  have hstrict : cols.Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    apply (hs.sublist (run_records_sublist m hr)).imp_of_mem
    intro x y hx hy hlt
    have hq := (runs_homogeneous hr hx).trans (runs_homogeneous hr hy).symm
    have hu := Nat.div_add_mod x m
    have hv := Nat.div_add_mod y m
    rw [hq] at hu
    change x % m < y % m
    omega
  have hsort : cols.toFinset.sort = cols :=
    (List.toFinset_sort _ (hstrict.imp fun hh => ne_of_lt hh)).mpr (hstrict.imp le_of_lt)
  have heq : depthList (r.columns m) = ColumnTurnsRAM.columnDepths hm r.records := by
    simp only [Run.columns, dite_eq_left hm, depthList]
    change cols.toFinset.sort.map Fin.succ = _
    rw [hsort]
    simp only [cols, ColumnTurnsRAM.columnDepths, List.map_map]
    rfl
  rw [heq, ColumnTurnsRAM.encode_columnWord]

namespace RunTurnsRAM

def forRun (m h b input : ℕ) (r : Run) : Layout :=
  ⟨h, b, r.first / m, m, input, r.records.length⟩

/-- The native template emits the geometric batch, move for move,
for a run of strictly sorted records. -/
theorem templateWords_eq_batch {m h : ℕ} (rows : Fin h ↪ Fin m) (b input : ℕ)
    (hb : ∀ a, (rows a).val = b + a.val) (hm : 0 < m) {l : List ℕ}
    (hs : l.Pairwise (· < ·)) {r : Run} (hr : r ∈ runs m l) (w : List (Move 2)) :
    templateWords (forRun m h b input r) r.records w =
      List.map ColumnTurnsRAM.encodeMove
        (batchWord (depthList (maskRows rows (r.first / m))) (depthList (r.columns m)) w) := by
  induction w with
  | nil => rfl
  | cons v vs ih =>
    rcases v with ⟨a, ⟨d, side⟩, θ⟩
    simp only [templateWords, batchWord, List.flatMap_cons, List.map_append] at ih ⊢
    rw [← ih]
    congr 1
    fin_cases d
    · simp [turnWords, expandReferenceTurn, depthsFor, layerWord, ColumnTurnsRAM.encodeMove]
    · simpa [turnWords, forRun, expandReferenceTurn, depthsFor] using
        (encode_rowWord rows b (r.first / m) hb a side θ).symm
    · simpa [turnWords, forRun, expandReferenceTurn, depthsFor] using
        (encode_runColumns hm hs hr a side θ).symm

end RunTurnsRAM

end Rubik.Cube
