module

public import Rubik.Slotnet61IntegerSelection
public import Rubik.ColumnIncidenceRAM
import Mathlib.Tactic

/-! Generate incidence records by visiting the rows and the column of each
event once. Bucketing these records yields the lists consumed by the trials. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores

open Finset ColumnConditionalExpectation

variable {m : ℕ}

noncomputable def Entry.depths (e : Entry m) : List (Fin m) :=
  e.column :: e.rows.toList

theorem Entry.mem_depths (e : Entry m) (j : Fin m) :
    j ∈ e.depths ↔ e.touched j = true := by
  simp [Entry.depths, Entry.touched]

theorem Entry.depths_nodup (e : Entry m) (hc : e.column ∉ e.rows) : e.depths.Nodup := by
  simp [Entry.depths, hc, nodup_toList]

/-- The first coordinate is the depth's bucket, and the second is the event
stored in that bucket. An array implementation stores an event index. -/
noncomputable def incidenceInputs (blocks : List (SelectionBlock m)) : List (Fin m × Entry m) :=
  (entries blocks).flatMap fun e => e.depths.map fun j => (j, e)

private theorem entry_disjoint (u : ℕ) (blocks : List (SelectionBlock m))
    (hv : ∀ b ∈ blocks, b.Valid u) (e : Entry m) (he : e ∈ entries blocks) : e.column ∉ e.rows := by
  obtain ⟨b, hb, hs⟩ := List.mem_flatMap.mp he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
  exact (hv b hb).2.2 c hc

private theorem list_keep_one {A : Type*} [DecidableEq A] (xs : List A) (hn : xs.Nodup) (j : A) :
    xs.filter (fun k => decide (k = j)) = if j ∈ xs then [j] else [] := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hno, hnd⟩ := List.nodup_cons.mp hn
    by_cases h : a = j
    · subst a
      simp [ih hnd, hno]
    · simp [ih hnd, h, Ne.symm h]

theorem incidenceInputs_bucket (u : ℕ) (blocks : List (SelectionBlock m))
    (hv : ∀ b ∈ blocks, b.Valid u) (j : Fin m) :
    (((incidenceInputs blocks).filter fun r => decide (r.1 = j)).map Prod.snd) = adjacent blocks j := by
  unfold incidenceInputs adjacent
  let E := entries blocks
  have hgood (e : Entry m) (he : e ∈ E) : e.depths.Nodup :=
    e.depths_nodup (entry_disjoint u blocks hv e he)
  have h (xs : List (Entry m)) (hx : ∀ e ∈ xs, e.depths.Nodup) :
      (((xs.flatMap fun e => e.depths.map fun k => (k, e)).filter fun r =>
          decide (r.1 = j)).map Prod.snd) = xs.filter (·.touched j) := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons, List.filter_append, List.map_append, List.filter_map, List.map_map,
        ih (fun f hf => hx f (List.mem_cons_of_mem _ hf))]
      change (((e.depths.filter fun k => decide (k = j)).map fun _ => e) ++ _) = _
      rw [list_keep_one _ (hx e List.mem_cons_self)]
      by_cases he : j ∈ e.depths
      · simp only [he, ite_true, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.filter_cons, (e.mem_depths j).mp he]
      · have ht : e.touched j = false := Bool.eq_false_iff.mpr (fun ht => he ((e.mem_depths j).mpr ht))
        simp only [he, ite_false, List.map_nil, List.nil_append, List.filter_cons, ht, Bool.false_eq_true]
  exact h E hgood

theorem incidenceInputs_length (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (hv : ∀ b ∈ blocks, b.Valid u) :
    (incidenceInputs blocks).length = visits (SelectionBlock.events u scramble blocks) := by
  rw [visits_eq _ (by
    intro e he
    rw [← entries_events] at he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    exact entry_disjoint u blocks hv d hd)]
  simp only [incidenceInputs, List.length_flatMap, List.length_map, Entry.depths, List.length_cons,
    length_toList, ← entries_events blocks u scramble, List.map_map]
  rfl

theorem gridIncidenceInputs_length_le {u W : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (scramble : List (Move m)) : (incidenceInputs (gridSelection u W D)).length ≤ 22 * m ^ 2 := by
  rw [incidenceInputs_length u scramble _ (fun b hb => (gridSelection_valid D hb).1)]
  exact gridSelection_visits_le hu D scramble

noncomputable def indexedIncidences (blocks : List (SelectionBlock m)) :
    List (Fin m × Fin (entries blocks).length) :=
  (List.finRange (entries blocks).length).flatMap fun i =>
    ((entries blocks).get i).depths.map fun j => (j, i)

theorem indexedIncidences_decode (blocks : List (SelectionBlock m)) :
    ((indexedIncidences blocks).map fun (j, i) => (j, (entries blocks).get i)) =
      incidenceInputs blocks := by
  rw [indexedIncidences, incidenceInputs]
  conv_rhs => rw [← List.map_get_finRange (entries blocks)]
  simp only [List.map_flatMap, List.flatMap_map, Function.comp_def, List.map_map]

theorem indexedIncidences_length (blocks : List (SelectionBlock m)) :
    (indexedIncidences blocks).length = (incidenceInputs blocks).length := by
  rw [← indexedIncidences_decode, List.length_map]

theorem indexedIncidences_bucket (u : ℕ) (blocks : List (SelectionBlock m))
    (hv : ∀ b ∈ blocks, b.Valid u) (j : Fin m) :
    (((indexedIncidences blocks).filter fun r => decide (r.1 = j)).map fun r =>
      (entries blocks).get r.2) = adjacent blocks j := by
  rw [← incidenceInputs_bucket u blocks hv j, ← indexedIncidences_decode]
  simp only [List.filter_map, List.map_map, Function.comp_def]

open Cslib.WordRAM in
theorem exec_grid_incidence {u W wordWidth src hBase nBase : ℕ} (hu : 0 < u)
    (D : Finset (Fin m)) (scramble : List (Move m)) (x : Data 14) :
    let links := indexedIncidences (gridSelection u W D)
    let link (i : ℕ) := (links[i]?.map fun r => (r.1.val, r.2.val)).getD (0, 0)
    let n := links.length
    ColumnIncidenceRAM.Registers x src hBase nBase n →
    x.regs ColumnIncidenceRAM.cursor = 0 →
    hBase + m ≤ nBase →
    nBase + 2 * n ≤ src →
    Fits wordWidth (src + 2 * n + 2) →
    (∀ i < n, x.mem (src + 2 * i) = (link i).1 ∧ x.mem (src + 2 * i + 1) = (link i).2) →
    (∀ k < m, x.mem (hBase + k) = 0) →
    ∃ y, ExecWithin wordWidth ColumnIncidenceRAM.code x y (352 * m ^ 2 + 2) ∧
      ColumnIncidenceRAM.BucketMemory y.mem hBase nBase m n (fun i => (link i).1) (fun i => (link i).2) := by
  intro links link n hr hc hs hi hw hin hz
  have hk (i : ℕ) (hi : i < n) : (link i).1 < m := by
    change ((links[i]?.map fun r => (r.1.val, r.2.val)).getD (0, 0)).1 < m
    rw [List.getElem?_eq_getElem hi]
    exact links[i].1.isLt
  obtain ⟨y, he, hm, _⟩ := ColumnIncidenceRAM.exec x (fun i => (link i).1) (fun i => (link i).2)
    hr hc hs hi hw hk hin hz
  have hn : n ≤ 22 * m ^ 2 :=
    (indexedIncidences_length (gridSelection u W D)).trans_le (gridIncidenceInputs_length_le hu D scramble)
  exact ⟨y, he.mono (by omega), hm⟩

end Rubik.Cube.Slotnet61.IntegerScores
