module

public import Rubik.Slotnet61PlanPhysical
public import Rubik.OneTurnScheduleGrid
import Mathlib.Tactic

/-! Compile and execute the routing plans on the cross-strip center orbits. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Slotnet59 Network Finset

/-- The orbits of a reachable state have the required balanced color counts. -/
noncomputable def reachableColoring {m : ℕ} (e d : Fin (m + 1)) (scramble : List (Move m)) :
    BalancedColoring :=
  ⟨faceIndex ∘ orbitColor e d (execute scramble solved), by
    obtain ⟨p, hp⟩ := orbitColor_reordered e d scramble
    exact ⟨p, by rw [← labeled_solved_orbit e d, hp]; rfl⟩⟩

noncomputable def choicesFor {m : ℕ} (scramble : List (Move m)) (t : OneTurnStage)
    (e d : Fin (m + 1)) : Bool :=
  routeBit (reachableColoring e d scramble) t

/-- Process each strip with the stage-dependent sub-strip widths. -/
noncomputable def compileGrid {m : ℕ} (u W : ℕ) (D : Finset (Fin m))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) : List (Move m) :=
  (partitionStrips D W).flatMap fun (rows, cols) => compileStrip u rows cols choice

theorem compileGrid_action {m : ℕ} (hm : 2 ≤ m) {u : ℕ} (hu : 0 < u) (W : ℕ)
    (D : Finset (Fin m)) (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) :
    eval permutation (compileGrid u W D choice) =
      eval permutation (schedule.plan (partitionStrips D W) choice) := by
  apply OneTurnSchedule.eval_flatMap_congr
  intro pair hp
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  let S := stripRowsWithin D W k
  exact compileStrip_action hm hu _ _ (depthList_nodup S) (depthList_nodup (D \ S))
    (depthList_nonzero S) (depthList_nonzero (D \ S))
    (OneTurnSchedule.disjoint_depths S (D \ S) disjoint_sdiff) choice

/-- The compiled grid reads and changes each orbit independently. -/
theorem compileGrid_cell {m : ℕ} (hm : 2 ≤ m) {u : ℕ} (hu : 0 < u) (W : ℕ)
    (D : Finset (Fin m)) (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool)
    (q : State m) (i j : Fin m) (hne : i ≠ j) :
    faceIndex ∘ orbitColor j.succ i.succ (execute (compileGrid u W D choice) q) =
      if i ∈ D ∧ j ∈ D ∧ i.val / W ≠ j.val / W then
        eval id (schedule.stages.map fun t => colorOption t (choice t j.succ i.succ))
          (faceIndex ∘ orbitColor j.succ i.succ q)
      else faceIndex ∘ orbitColor j.succ i.succ q := by
  have h := schedule.execute_partitionStrips (w := W) D choice q i j hne
  simpa only [execute, ← compileGrid_action hm hu W D choice] using h

set_option maxRecDepth 4096 in
theorem compileGrid_sorts {m : ℕ} (hm : 2 ≤ m) {u : ℕ} (hu : 0 < u) (W : ℕ)
    (D : Finset (Fin m)) (scramble : List (Move m)) (i j : Fin m)
    (hi : i ∈ D) (hj : j ∈ D) (hdiff : i.val / W ≠ j.val / W) :
    orbitColor j.succ i.succ
      (execute (compileGrid u W D (choicesFor scramble)) (execute scramble solved)) =
      orbitColor j.succ i.succ solved := by
  have hne : i ≠ j := fun h => hdiff (congrArg (fun k : Fin m => k.val / W) h)
  have h := compileGrid_cell hm hu W D (choicesFor scramble) (execute scramble solved) i j hne
  rw [ite_eq_left ⟨hi, hj, hdiff⟩] at h
  have hs := routeBit_sorts (reachableColoring j.succ i.succ scramble)
  have hc : (reachableColoring j.succ i.succ scramble).val =
      faceIndex ∘ orbitColor j.succ i.succ (execute scramble solved) := rfl
  have hbits (t : OneTurnStage) : routeBit (reachableColoring j.succ i.succ scramble) t =
      choicesFor scramble t j.succ i.succ := rfl
  simp only [hbits, hc] at hs
  rw [show schedule.stages = physicalStages from rfl, hs,
    ← labeled_solved_orbit j.succ i.succ] at h
  funext k
  exact faceIndex_injective (congrFun h k)

theorem compileGrid_fixes_oneDepth {m : ℕ} (hm : 2 ≤ m) {u : ℕ} (hu : 0 < u) (W : ℕ)
    (D : Finset (Fin m)) (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool)
    (i : Fin m) (s : Sticker m) (hs : OneDepth i.succ s) :
    eval permutation (compileGrid u W D choice) s = s := by
  rw [compileGrid_action hm hu W D choice]
  exact schedule.partitionStrips_fixes_oneDepth (w := W) D (by omega) choice i s hs

end Rubik.Cube.Slotnet61
