module

public import Rubik.Slotnet61Execution
import Mathlib.Tactic

/-! The sparse walks only turn their declared row and column depths and
the outer layers. This allows the same compiled word on a padded odd cube. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Slotnet59 Finset OneTurnStage

private theorem batch_avoids {m : ℕ} (d : Fin (m + 1)) (hd : d ≠ 0)
    (rows : List (Fin (m + 1))) (hr : d ∉ rows) (word : List (Move 2)) :
    ∀ u ∈ batchWord rows [] word, u.2.1.1 ≠ d := by
  intro u hu
  obtain ⟨⟨a, ⟨i, b⟩, t⟩, _, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
  change j ∈ depthsFor rows [] i at hj
  change j ≠ d
  fin_cases i
  · simp [depthsFor] at hj
    simpa [hj] using hd.symm
  · exact fun h => hr (h ▸ hj)
  · simp [depthsFor] at hj

private theorem sparseStripWord_avoids {m : ℕ} (d : Fin (m + 1)) (hd : d ≠ 0)
    (rows cols : List (Fin (m + 1))) (hr : d ∉ rows) (hc : d ∉ cols)
    (t : OneTurnStage) (patterns : List (Finset (Fin (m + 1))))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    ∀ u ∈ t.sparseStripWord rows cols patterns choice, u.2.1.1 ≠ d := by
  have inv {u : Move m} (h : u.2.1.1 ≠ d) : (inverse u).2.1.1 ≠ d := by
    rcases u with ⟨axis, coord, angle⟩
    cases angle <;> exact h
  have hwalk := OneTurnStrip.sparseColumnWord_supported inverse rows
    (fun r => batchWord [r] [] t.switch) t.columnAt (columnSetting rows choice)
    patterns cols (fun u => u.2.1.1 ≠ d) (fun _ => inv)
    (fun r hr' => batch_avoids d hd [r] (fun h => hr ((List.mem_singleton.mp h).symm ▸ hr')) t.switch)
    (fun c hc' h => hc (h ▸ hc'))
  intro u hu
  simp only [sparseStripWord, List.mem_append] at hu
  rcases hu with (hb | hw) | hi
  · exact batch_avoids d hd rows hr t.baseline u hb
  · exact hwalk u hw
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    exact inv (batch_avoids d hd rows hr t.baseline v (List.mem_reverse.mp hv))

theorem substripWord_avoids_of {m : ℕ} (d : Fin (m + 1)) (hd : d ≠ 0)
    (rows cols : List (Fin (m + 1))) (hr : d ∉ rows) (hc : d ∉ cols)
    (t : OneTurnStage) (width : ℕ) (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (patterns : List (Fin (m + 1)) → List (Finset (Fin (m + 1)))) :
    ∀ v ∈ t.substripWord cols choice patterns (RowChunks.chunks width rows),
      v.2.1.1 ≠ d := by
  let blocks := RowChunks.chunks width rows
  have hb (bs : List (List (Fin (m + 1)))) (hbs : ∀ b ∈ bs, b ∈ blocks) (j : ℕ) :
      ∀ v ∈ framedBlocks t cols choice patterns j bs, v.2.1.1 ≠ d := by
    induction bs generalizing j with
    | nil => simp [framedBlocks]
    | cons b bs ih =>
      have hsub := (RowChunks.mem_chunks _ _ _ (hbs b List.mem_cons_self)).1
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact sparseStripWord_avoids d hd b cols (fun h => hr (hsub.subset h)) hc _ _ _ v hv
      · exact ih (fun b h => hbs b (List.mem_cons_of_mem _ h)) (j + 1) v hv
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact hb blocks (fun _ h => h) 0 v h
  · obtain ⟨l, hl, hm⟩ := List.mem_flatten.mp h
    have he : l = cols.map t.columnAt := (List.mem_replicate.mp hl).2
    rw [he] at hm
    obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hm
    change c ≠ d
    exact fun he => hc (he ▸ hmem)

theorem substripWord_avoids {m : ℕ} (d : Fin (m + 1)) (hd : d ≠ 0)
    (rows cols : List (Fin (m + 1))) (hr : d ∉ rows) (hc : d ∉ cols)
    (i : Fin 61) (width : ℕ) (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (patterns : List (Fin (m + 1)) → List (Finset (Fin (m + 1)))) :
    ∀ v ∈ (stageAt i).substripWord cols choice patterns (RowChunks.chunks width rows),
      v.2.1.1 ≠ d :=
  substripWord_avoids_of d hd rows cols hr hc (stageAt i) width choice patterns

theorem compileGrid_avoids {m : ℕ} (u W : ℕ) (D : Finset (Fin m))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool)
    (i : Fin m) (hi : i ∉ D) : ∀ v ∈ compileGrid u W D choice, v.2.1.1 ≠ i.succ := by
  intro v hv
  obtain ⟨pair, hp, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨t, _, hv⟩ := List.mem_flatMap.mp hv
  exact substripWord_avoids i.succ i.succ_ne_zero _ _
    (fun h => hi (mem_inter.mp ((mem_depthList _ i).mp h)).2)
    (fun h => hi (mem_sdiff.mp ((mem_depthList _ i).mp h)).1) _ _ _ _ v hv

end Rubik.Cube.Slotnet61
