module

public import Rubik.Slotnet61LookaheadCoreInput
public import Rubik.Slotnet61CoreOdd
public import Rubik.Slotnet61LookaheadBound
import all Rubik.Slotnet61CoreOdd
import Mathlib.Tactic

/-! Move counts and correctness of the native lookahead output. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Core

open Cslib.WordRAM IntegerScores Filter
open Rubik.Cube.Slotnet61.CoreRAM (Layout cat)

theorem moves (l : GridStep.Layout) (hd : l.active ≤ l.side) (hm : 2 ≤ l.side)
    (hu : 0 < l.unit) (hW : 0 < l.superWidth) (scramble : List (Move l.side))
    (rank : EvenWires ≃ Fin letters) {policy : RoutingPolicy} (rates : CertifiedRates policy)
    (mem : ℕ → ℕ)
    (hroute : ∀ r c : Fin l.side, r ≠ c → ∀ i : Fin 61,
      let p := Selection.chooseRows policy l.unit scramble (events l.unit l.superWidth (activeDepths l.side l.active))
        (DepthSelection.alphabetList rank)
      (mem (l.masks + (r.val * l.side + c.val))).testBit i.val =
        choicesFor policy (scramble ++ sampleRows p) (refinedStageAt i) c.succ r.succ) :
    let a := Selection.chooseRows policy l.unit scramble (events l.unit l.superWidth (activeDepths l.side l.active))
      (DepthSelection.alphabetList rank)
    let grid := (GridJobs.jobsFor hd (GridRAM.parameters l.unit).width l.superWidth).flatMap (GridEmitter.jobWord (GridRAM.parameters l.unit) l mem)
    let repair := RepairRAM.repairWord l.active l.superWidth (execute scramble solved) rank.symm (rank ∘ a)
    eval permutation grid =
      eval permutation (emitGrid l.unit l.superWidth (activeDepths l.side l.active)
        (choicesFor policy (scramble ++ sampleRows a))) ∧
      ((sampleRows a).length : ℝ) + (grid ++ repair).length ≤
        gridBudget l.side l.unit l.superWidth + 12688 * (l.side + 1) + 144 * l.side * l.superWidth := by
  let D := activeDepths l.side l.active
  let a := Selection.chooseRows policy l.unit scramble (events l.unit l.superWidth D) (DepthSelection.alphabetList rank)
  let sample := rank ∘ a
  let grid := (GridJobs.jobsFor hd (GridRAM.parameters l.unit).width l.superWidth).flatMap (GridEmitter.jobWord (GridRAM.parameters l.unit) l mem)
  let repair := RepairRAM.repairWord l.active l.superWidth (execute scramble solved) rank.symm sample
  have hEq : rank.symm ∘ sample = a := funext (fun j => rank.symm_apply_apply (a j))
  have hroute' : ∀ r c : Fin l.side, r ≠ c → ∀ i : Fin 61,
      (mem (l.masks + (r.val * l.side + c.val))).testBit i.val =
        choicesFor policy (scramble ++ sampleRows (rank.symm ∘ sample)) (refinedStageAt i) c.succ r.succ := by
    rw [hEq]
    exact hroute
  have hOver : (gridOverweight l.unit l.superWidth D (choicesFor policy (scramble ++ sampleRows a)) : ℝ) ≤
      61 * l.side ^ 2 * (72057594037927935 / 72057594037927936 : ℝ) ^ l.unit := by
    exact chooseRows_overweight rates hu D scramble _ (DepthSelection.mem_alphabetList rank)
  have hG := GridRAM.grid_action l hd hm hu hW _ mem hroute
  have hLen := GridRAM.grid_length l hd (by omega) hu hW scramble rank.symm sample mem policy hroute'
    (by rw [hEq]; exact hOver)
  rw [hEq] at hLen
  have hR : repair.length ≤ 144 * (l.side * l.superWidth) := RepairRAM.repairWord_length_le hW _ _ _
  change _ = _ ∧ ((sampleRows a).length : ℝ) + (grid ++ repair).length ≤ _
  refine ⟨hG, ?_⟩
  have hRep : (repair.length : ℝ) ≤ 144 * (l.side * l.superWidth) := by exact_mod_cast hR
  simp only [List.length_append, Nat.cast_add]
  linarith

theorem even_word {m u W : ℕ} (policy : RoutingPolicy) (hm : 2 ≤ m) (hu : 0 < u) (q : List (Move m))
    (a : Fin m → EvenWires) (rank : EvenWires ≃ Fin letters) (grid : List (Move m))
    (hExceptional : ∀ (d : Fin m) (s : Sticker m), OneDepth d.succ s → execute q solved s = solved s)
    (hGrid : eval permutation grid =
      eval permutation (emitGrid u W (activeDepths m m) (choicesFor policy (q ++ sampleRows a)))) :
    let repair := RepairRAM.repairWord m W (execute q solved) rank.symm (rank ∘ a)
    Solves (sampleRows a ++ (grid ++ repair)) (execute q solved) := by
  let prepared := execute (q ++ sampleRows a) solved
  let main := emitGrid u W (activeDepths m m) (choicesFor policy (q ++ sampleRows a))
  let repair := RepairRAM.repairWord m W (execute q solved) rank.symm (rank ∘ a)
  have cat (v w : List (Move m)) (s : State m) : execute (v ++ w) s = execute w (execute v s) :=
    (centerGrid m faceIndex).execute_append v w s
  have hAlphabet : rank.symm ∘ (rank ∘ a) = a := funext fun j => rank.symm_apply_apply (a j)
  have hSolve := RepairRAM.solvesLookahead policy hm hu (d := m) (W := W) q rank.symm (rank ∘ a) prepared
  rw [hAlphabet] at hSolve
  have hex (d : Fin m) (s : Sticker m) (hs : OneDepth d.succ s) : prepared s = solved s := by
    unfold prepared
    rw [cat, execute_of_fixed _ _ _ (sampleRows_fixes_exceptional hm a d s hs)]
    exact hExceptional d s hs
  have hDone : Solves repair (execute main prepared) :=
    hSolve (fun _ _ _ _ _ => rfl) (fun i j _ h => (h.elim (Nat.not_le_of_lt i.isLt) (Nat.not_le_of_lt j.isLt)).elim) hex
  change execute (sampleRows a ++ (grid ++ repair)) (execute q solved) = solved
  rw [cat, cat grid repair, ← cat q (sampleRows a)]
  change execute repair (prepared ∘ (eval permutation grid).symm) = solved
  rw [hGrid]
  exact hDone

theorem odd_word {m u W : ℕ} (policy : RoutingPolicy) (hm : 0 < m) (hu : 0 < u) (_hW : 0 < W)
    (q : List (Odd.Move m)) (a : Fin (m + 1) → EvenWires)
    (rank : EvenWires ≃ Fin letters) (grid : List (Move (m + 1)))
    (he : ∀ (d : Fin (m + 1)) (s : Odd.Sticker m), d ≠ 0 → Odd.LocalSticker d s →
      Odd.execute q Odd.solved s = Odd.solved s)
    (hg : eval permutation grid =
      eval permutation (emitGrid u W (activeDepths (m + 1) m)
        (choicesFor policy (q.flatMap Odd.expandMove ++ sampleRows a))))
    (ha : ∀ v ∈ grid, v.2.1.1 ≠ Fin.last (m + 1)) :
    let q' := execute (q.flatMap Odd.expandMove) solved
    let repair := RepairRAM.repairWord m W q' rank.symm (rank ∘ a)
    Odd.execute (sampleOddRows a ++ (grid ++ repair).map Odd.collapseMove) (Odd.execute q Odd.solved) = Odd.solved := by
  let original := q.flatMap Odd.expandMove
  let sampled := sampleOddRows a
  let probe := original ++ sampleRows a
  let sampledState := Odd.execute sampled (Odd.execute q Odd.solved)
  let padded := sampledState ∘ Odd.collapseSticker
  let q' := execute original solved
  let repair := RepairRAM.repairWord m W q' rank.symm (rank ∘ a)
  let main := emitGrid u W (activeDepths (m + 1) m) (choicesFor policy probe)
  have halphabet : rank.symm ∘ (rank ∘ a) = a := funext (fun j => rank.symm_apply_apply _)
  have hpadded (p : Sticker (m + 1)) (h : ∃ i : Fin (m + 1),
      DepthsIn (fun x => x = 0 ∨ x = i.succ ∨ x = Fin.last (m + 1)) p) : padded p = solved p := by
    obtain ⟨i, hi⟩ := h
    obtain ⟨d, hd, hs⟩ := Odd.collapse_local_at hm i p hi
    have hf := sampleOddRows_fixes a d hd (Odd.collapseSticker p) hs
    have hb := (Equiv.symm_apply_eq _).mpr hf.symm
    change Odd.execute q Odd.solved ((eval Odd.permutation sampled).symm (Odd.collapseSticker p)) = _
    rw [hb]
    exact he d _ hd hs
  have hReach : execute (original ++ sampled.flatMap Odd.expandMove) solved = padded := by
    rw [show original ++ sampled.flatMap Odd.expandMove = (q ++ sampled).flatMap Odd.expandMove from
      (List.flatMap_append ..).symm]
    change execute ((q ++ sampled).flatMap Odd.expandMove) (Odd.solved ∘ Odd.collapseSticker) = _
    rw [Odd.execute_expandWord]
    unfold padded sampledState Odd.execute
    rw [eval_append]
    rfl
  have hActive (i j : Fin (m + 1)) (hne : i ≠ j) (hi : i.val < m) (hj : j.val < m) :
      orbitColor i.succ j.succ padded = orbitColor i.succ j.succ (execute probe solved) := by
    rw [← hReach, cat, show execute probe solved = execute (sampleRows a) q' from cat ..]
    exact sampleOddRows_color a j i (fun h => by simp [h] at hj)
      (fun h => by simp [h] at hi) hne.symm q'
  have hInactive (i j : Fin (m + 1)) (_ : i ≠ j) (h : m ≤ i.val ∨ m ≤ j.val) :
      orbitColor i.succ j.succ padded = orbitColor i.succ j.succ solved := by
    funext k
    apply hpadded
    rcases h with hi | hj
    · have heq : i = Fin.last m := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) hi)
      subst i
      exact ⟨j, fun ax => (Odd.speffz_depths (Fin.last m).succ j.succ k ax).imp_right Or.symm⟩
    · have heq : j = Fin.last m := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) hj)
      subst j
      exact ⟨i, Odd.speffz_depths i.succ (Fin.last m).succ k⟩
  have hLocal (i : Fin (m + 1)) (p : Sticker (m + 1)) (hi : OneDepth i.succ p) : padded p = solved p :=
    hpadded p ⟨i, fun ax => (hi ax).imp_right Or.inl⟩
  have hSolve : Solves repair (execute main padded) := by
    have hs := RepairRAM.solvesLookahead policy (by omega : 2 ≤ m + 1) hu (d := m) (W := W)
      original rank.symm (rank ∘ a) padded
    rw [halphabet] at hs
    exact hs hActive hInactive hLocal
  have hAvoid : ∀ v ∈ grid ++ repair, v.2.1.1 ≠ Fin.last (m + 1) := by
    intro v hv
    exact (List.mem_append.mp hv).elim (ha v)
      (RepairRAM.avoids q' rank.symm (rank ∘ a) (Fin.last m) (by rfl) v)
  let suffix := (grid ++ repair).map Odd.collapseMove
  have hExec : execute (grid ++ repair) padded = solved := by
    rw [cat]
    change execute repair (padded ∘ (eval permutation grid).symm) = solved
    rw [hg]
    exact hSolve
  change Odd.execute (sampled ++ suffix) (Odd.execute q Odd.solved) = Odd.solved
  have heq : Odd.execute (sampled ++ suffix) (Odd.execute q Odd.solved) =
      Odd.execute suffix sampledState := by unfold Odd.execute sampledState; rw [eval_append]; rfl
  rw [heq]
  funext p
  obtain ⟨s, rfl⟩ := Odd.collapseSticker_surjective m p
  have h := congrFun (Odd.execute_expandWord suffix sampledState) s
  rw [show suffix.flatMap Odd.expandMove = grid ++ repair from Odd.expand_collapse_word _ hAvoid] at h
  change execute (grid ++ repair) padded s = Odd.execute suffix sampledState (Odd.collapseSticker s) at h
  rw [← h, hExec]
  rfl

end Rubik.Cube.Slotnet61.Lookahead.Core
