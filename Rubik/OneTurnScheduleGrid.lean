module

public import Rubik.OneTurnSchedule
public import Rubik.Slotnet59Execute
import Mathlib.Tactic

/-! Apply a checked schedule independently to the strips of the center grid. -/

@[expose] public section

namespace Rubik.Cube.OneTurnSchedule

open Slotnet59 Finset

variable (schedule : OneTurnSchedule)

def plan {m : ℕ} (strips : List (List (Fin (m + 1)) × List (Fin (m + 1))))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) : List (Move m) :=
  strips.flatMap fun strip => schedule.runStrip strip.1 strip.2 choice

theorem execute_partitionStrips {m w : ℕ} (D : Finset (Fin m))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) (q : State m)
    (i j : Fin m) (hne : i ≠ j) :
    let word := schedule.plan (partitionStrips D w) choice
    faceIndex ∘ orbitColor j.succ i.succ (execute word q) =
      if i ∈ D ∧ j ∈ D ∧ i.val / w ≠ j.val / w then
        eval id (schedule.stages.map fun t => colorOption t (choice t j.succ i.succ))
          (faceIndex ∘ orbitColor j.succ i.succ q)
      else faceIndex ∘ orbitColor j.succ i.succ q := by
  let grid := centerGrid m faceIndex
  let hit (k : ℕ) := decide (i ∈ D ∧ j ∈ D ∧ i.val / w = k ∧ j.val / w ≠ k)
  let action : Option (Fin 24 → Fin 6) → Option (Fin 24 → Fin 6) := Option.map (fun q =>
    eval id (schedule.stages.map fun t => colorOption t (choice t j.succ i.succ)) q)
  let words (k : ℕ) := schedule.runStrip (depthList (stripRowsWithin D w k))
    (depthList (D \ stripRowsWithin D w k)) choice
  have hexec (k : ℕ) (_ : k ∈ List.range (m / w + 1)) (r : State m) :
      grid.cell (grid.execute (words k) r) j i =
        if hit k then action (grid.cell r j i) else grid.cell r j i := by
    change grid.cell (execute (words k) r) j i = _
    have H := schedule.runStrip_cell (stripRowsWithin D w k) (D \ stripRowsWithin D w k)
      disjoint_sdiff choice r i j hne
    dsimp only at H
    have he : (i ∈ stripRowsWithin D w k ∧ j ∈ D \ stripRowsWithin D w k) ↔
        i ∈ D ∧ j ∈ D ∧ i.val / w = k ∧ j.val / w ≠ k := by
      simp only [stripRowsWithin, RectangleStage.stripRows, mem_inter, mem_sdiff,
        mem_filter, mem_univ, true_and]
      tauto
    by_cases hh : i ∈ stripRowsWithin D w k ∧ j ∈ D \ stripRowsWithin D w k
    · rw [ite_eq_left hh] at H
      simpa only [grid, words, hit, action, decide_eq_true_eq, ite_eq_left (he.mp hh)] using H
    · rw [ite_eq_right hh] at H
      simpa only [grid, words, hit, action, decide_eq_true_eq, ite_eq_right (mt he.mpr hh)] using H
  have huniq (k : ℕ) (_ : k ∈ List.range (m / w + 1)) (l : ℕ) (_ : l ∈ List.range (m / w + 1))
      (hk : hit k = true) (hl : hit l = true) : k = l :=
    (of_decide_eq_true hk).2.2.1.symm.trans (of_decide_eq_true hl).2.2.1
  have hany : (List.range (m / w + 1)).any hit = true ↔ i ∈ D ∧ j ∈ D ∧ i.val / w ≠ j.val / w := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k, _, hk⟩
      obtain ⟨hi, hj, he, hn⟩ := of_decide_eq_true hk
      exact ⟨hi, hj, fun h => hn (h.symm.trans he)⟩
    · rintro ⟨hi, hj, h⟩
      exact ⟨i.val / w,
        List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)),
        decide_eq_true ⟨hi, hj, rfl, Ne.symm h⟩⟩
  have h := RectangleStage.execute_unique (grid := grid) _ words hit action j i hexec
    List.nodup_range huniq q
  have hword : (List.range (m / w + 1)).flatMap words =
      schedule.plan (partitionStrips D w) choice := by
    simp only [OneTurnSchedule.plan, partitionStrips, List.flatMap_map, words]
  rw [hword] at h
  simp only [grid, centerGrid, Ne.symm hne, ite_false, action, Option.map_some, hany] at h
  dsimp only
  split
  · rename_i hs
    rw [ite_eq_left hs] at h
    exact Option.some.inj h
  · rename_i hs
    rw [ite_eq_right hs] at h
    exact Option.some.inj h

theorem partitionStrips_fixes_oneDepth {m w : ℕ} (D : Finset (Fin m)) (hm : 1 < m)
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool)
    (i : Fin m) (s : Sticker m) (hs : OneDepth i.succ s) :
    eval permutation (schedule.plan (partitionStrips D w) choice) s = s := by
  obtain ⟨ref, rfl⟩ := liftOne_surjective_on i.succ s hs
  obtain ⟨j, hij⟩ : ∃ j : Fin m, i ≠ j := by
    let a : Fin m := ⟨0, by omega⟩
    by_cases hi : i = a
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [hi]
      exact fun he => Nat.zero_ne_one (congrArg Fin.val he)
    · exact ⟨a, hi⟩
  let words (k : ℕ) := schedule.runStrip (depthList (stripRowsWithin D w k))
    (depthList (D \ stripRowsWithin D w k)) choice
  have h (ts : List ℕ) : eval permutation (ts.flatMap words) (liftOne i.succ ref) =
      liftOne i.succ ref := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons, eval_append, Equiv.Perm.mul_apply]
      have hf  := schedule.runStrip_fixes_liftOne (stripRowsWithin D w t) (D \ stripRowsWithin D w t)
        disjoint_sdiff i j hij choice ref
      change eval permutation (words t) (liftOne i.succ ref) = _ at hf
      rw [hf, ih]
  simpa only [OneTurnSchedule.plan, partitionStrips, List.flatMap_map, words] using h _

end Rubik.Cube.OneTurnSchedule
