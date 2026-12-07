module

public import Rubik.Slotnet61RepairRAM
public import Rubik.Slotnet61LookaheadEmit
import Mathlib.Tactic

/-! The emitted local repairs finish the ordinary orbits that the grid pass leaves alone. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.RepairRAM

open IntegerScores

set_option maxRecDepth 4096 in
theorem solves {m d W u : ℕ} (hm : 2 ≤ m) (hu : 0 < u)
    (scramble : List (Move m)) (alphabet : Fin letters → EvenWires) (sample : Fin m → Fin letters)
    (prepared : State m)
    (hactive : ∀ i j : Fin m, i ≠ j → i.val < d → j.val < d →
      orbitColor i.succ j.succ prepared =
        orbitColor i.succ j.succ (execute (scramble ++ sampleRows (alphabet ∘ sample)) solved))
    (hinactive : ∀ i j : Fin m, i ≠ j → d ≤ i.val ∨ d ≤ j.val →
      orbitColor i.succ j.succ prepared = orbitColor i.succ j.succ solved)
    (hexceptional : ∀ (i : Fin m) (s : Sticker m), OneDepth i.succ s → prepared s = solved s) :
    let probe := scramble ++ sampleRows (alphabet ∘ sample)
    let main := compileGrid u W (activeDepths m d) (choicesFor probe)
    Solves (repairWord d W (execute scramble solved) alphabet sample) (execute main prepared) := by
  let probe := scramble ++ sampleRows (alphabet ∘ sample)
  let D := activeDepths m d
  let main := compileGrid u W D (choicesFor probe)
  let cell (p : Fin m × Fin m) := RepairTemplate.instantiate p.1.succ p.2.succ
    (RepairTemplate.forKey alphabet (keyOf (execute scramble solved) sample p))
  have hD (i : Fin m) : i ∈ D ↔ i.val < d := by
    simp [D, activeDepths]
  have hcell (q : State m) (i j : Fin m) (hne : i ≠ j) :=
    compileGrid_cell hm hu W D (choicesFor probe) q j i hne.symm
  have hkeep (i j : Fin m) (hne : i ≠ j) (h : ¬ (j ∈ D ∧ i ∈ D ∧ j.val / W ≠ i.val / W)) :
      orbitColor i.succ j.succ (execute main prepared) = orbitColor i.succ j.succ prepared := by
    have hq := hcell prepared i j hne
    rw [ite_eq_right h] at hq
    funext k
    exact faceIndex_injective (congrFun hq k)
  apply finish_orbits_list (by omega) _ _ (pairList_nodup m d W) cell
  · intro p hp
    exact (pair_shape (mem_pairList.mp hp)).1
  · intro i s hs
    rw [execute_of_fixed _ _ _ (compileGrid_fixes_oneDepth hm hu W D _ i s hs)]
    exact hexceptional i s hs
  · intro i j hne hOut
    by_cases h : i.val < d ∧ j.val < d
    · have hdiff : j.val / W ≠ i.val / W := by
        intro hd
        apply hOut
        apply mem_pairList.mpr
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, hd.symm⟩, h⟩
      have hp := hactive i j hne h.1 h.2
      have he := hcell prepared i j hne
      have hs := hcell (execute probe solved) i j hne
      rw [hp] at he
      have hgood := compileGrid_sorts hm hu W D probe j i ((hD j).mpr h.2) ((hD i).mpr h.1) hdiff
      have hEq : orbitColor i.succ j.succ (execute main prepared) =
          orbitColor i.succ j.succ (execute main (execute probe solved)) := by
        funext k
        apply faceIndex_injective
        exact congrFun (he.trans hs.symm) k
      exact hEq.trans hgood
    · have hi : d ≤ i.val ∨ d ≤ j.val := by omega
      exact (hkeep i j hne (fun hmem => h ⟨(hD i).mp hmem.2.1, (hD j).mp hmem.1⟩)).trans
        (hinactive i j hne hi)
  · intro p hp
    obtain ⟨hne, hSame, hi, hj⟩ := pair_shape (mem_pairList.mp hp)
    let before := reachableColoring p.1.succ p.2.succ scramble
    let after := localColoring (decide (p.2 < p.1)) before (alphabet (sample p.1)) (alphabet (sample p.2))
    have hbefore : CenterPlanRAM.cellColors (execute scramble solved) p.1 p.2 = before.val := by
      rw [CenterPlanRAM.cellColors, ite_eq_right hne]
      rfl
    have hword : cell p = RepairTemplate.instantiate p.1.succ p.2.succ (RepairTemplate.repair after) := by
      change RepairTemplate.instantiate _ _
        (RepairTemplate.forKey alphabet (keyOf (execute scramble solved) sample p)) = _
      rw [keyOf, hbefore, RepairTemplate.forKey_query]
    have hq : faceIndex ∘ orbitColor p.1.succ p.2.succ (execute main prepared) = after.val := by
      rw [hkeep p.1 p.2 hne (fun h => h.2.2 hSame.symm), hactive p.1 p.2 hne hi hj]
      exact congrArg Subtype.val (localColoring_eq scramble p.2 p.1 hne.symm (alphabet ∘ sample))
    rw [hword]
    exact (RepairTemplate.repair_instantiated (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
      (fun he => hne (Fin.succ_injective _ he)) after _ hq).2

set_option maxRecDepth 4096 in
theorem solvesLookahead {m d W u : ℕ} (policy : Lookahead.RoutingPolicy) (hm : 2 ≤ m) (hu : 0 < u)
    (scramble : List (Move m)) (alphabet : Fin letters → EvenWires) (sample : Fin m → Fin letters)
    (prepared : State m)
    (hactive : ∀ i j : Fin m, i ≠ j → i.val < d → j.val < d →
      orbitColor i.succ j.succ prepared =
        orbitColor i.succ j.succ (execute (scramble ++ sampleRows (alphabet ∘ sample)) solved))
    (hinactive : ∀ i j : Fin m, i ≠ j → d ≤ i.val ∨ d ≤ j.val →
      orbitColor i.succ j.succ prepared = orbitColor i.succ j.succ solved)
    (hexceptional : ∀ (i : Fin m) (s : Sticker m), OneDepth i.succ s → prepared s = solved s) :
    let probe := scramble ++ sampleRows (alphabet ∘ sample)
    let main := Lookahead.emitGrid u W (activeDepths m d) (Lookahead.choicesFor policy probe)
    Solves (repairWord d W (execute scramble solved) alphabet sample) (execute main prepared) := by
  let probe := scramble ++ sampleRows (alphabet ∘ sample)
  let D := activeDepths m d
  let main := Lookahead.emitGrid u W D (Lookahead.choicesFor policy probe)
  let cell (p : Fin m × Fin m) := RepairTemplate.instantiate p.1.succ p.2.succ
    (RepairTemplate.forKey alphabet (keyOf (execute scramble solved) sample p))
  have hD (i : Fin m) : i ∈ D ↔ i.val < d := by
    simp [D, activeDepths]
  have hcell (q : State m) (i j : Fin m) (hne : i ≠ j) :=
    Lookahead.emitGrid_cell hm hu W D (Lookahead.choicesFor policy probe) q j i hne.symm
  have hkeep (i j : Fin m) (hne : i ≠ j) (h : ¬ (j ∈ D ∧ i ∈ D ∧ j.val / W ≠ i.val / W)) :
      orbitColor i.succ j.succ (execute main prepared) = orbitColor i.succ j.succ prepared := by
    have hq := hcell prepared i j hne
    rw [ite_eq_right h] at hq
    funext k
    exact faceIndex_injective (congrFun hq k)
  apply finish_orbits_list (by omega) _ _ (pairList_nodup m d W) cell
  · intro p hp
    exact (pair_shape (mem_pairList.mp hp)).1
  · intro i s hs
    rw [execute_of_fixed _ _ _ (Lookahead.emitGrid_fixes_oneDepth hm hu W D _ i s hs)]
    exact hexceptional i s hs
  · intro i j hne hOut
    by_cases h : i.val < d ∧ j.val < d
    · have hdiff : j.val / W ≠ i.val / W := by
        intro hd
        apply hOut
        apply mem_pairList.mpr
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, hd.symm⟩, h⟩
      have hp := hactive i j hne h.1 h.2
      have he := hcell prepared i j hne
      have hs := hcell (execute probe solved) i j hne
      rw [hp] at he
      have hgood := Lookahead.emitGrid_sorts policy hm hu W D probe j i ((hD j).mpr h.2) ((hD i).mpr h.1) hdiff
      have hEq : orbitColor i.succ j.succ (execute main prepared) =
          orbitColor i.succ j.succ (execute main (execute probe solved)) := by
        funext k
        apply faceIndex_injective
        exact congrFun (he.trans hs.symm) k
      exact hEq.trans hgood
    · have hi : d ≤ i.val ∨ d ≤ j.val := by omega
      exact (hkeep i j hne (fun hmem => h ⟨(hD i).mp hmem.2.1, (hD j).mp hmem.1⟩)).trans
        (hinactive i j hne hi)
  · intro p hp
    obtain ⟨hne, hSame, hi, hj⟩ := pair_shape (mem_pairList.mp hp)
    let before := reachableColoring p.1.succ p.2.succ scramble
    let after := localColoring (decide (p.2 < p.1)) before (alphabet (sample p.1)) (alphabet (sample p.2))
    have hbefore : CenterPlanRAM.cellColors (execute scramble solved) p.1 p.2 = before.val := by
      rw [CenterPlanRAM.cellColors, ite_eq_right hne]
      rfl
    have hword : cell p = RepairTemplate.instantiate p.1.succ p.2.succ (RepairTemplate.repair after) := by
      change RepairTemplate.instantiate _ _
        (RepairTemplate.forKey alphabet (keyOf (execute scramble solved) sample p)) = _
      rw [keyOf, hbefore, RepairTemplate.forKey_query]
    have hq : faceIndex ∘ orbitColor p.1.succ p.2.succ (execute main prepared) = after.val := by
      rw [hkeep p.1 p.2 hne (fun h => h.2.2 hSame.symm), hactive p.1 p.2 hne hi hj]
      exact congrArg Subtype.val (localColoring_eq scramble p.2 p.1 hne.symm (alphabet ∘ sample))
    rw [hword]
    exact (RepairTemplate.repair_instantiated (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
      (fun he => hne (Fin.succ_injective _ he)) after _ hq).2

end Rubik.Cube.Slotnet61.RepairRAM
