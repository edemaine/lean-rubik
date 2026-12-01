module

public import Rubik.Slotnet61CoreRAM
public import Rubik.Slotnet61RepairCorrect
public import Rubik.Slotnet61EvenBound
import Mathlib.Tactic

/-! Bounds and cube-action guarantees for the corrected-color RAM solver. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.CoreRAM

open Cslib.WordRAM IntegerScores Filter

theorem moves (l : GridStep.Layout) (hd : l.active ≤ l.side) (hm : 2 ≤ l.side)
    (hu : 0 < l.unit) (hW : 0 < l.superWidth) (scramble : List (Move l.side))
    (rank : EvenWires ≃ Fin letters) (alphabet : List EvenWires) (hall : ∀ a : EvenWires, a ∈ alphabet)
    (mem : ℕ → ℕ)
    (hroute : ∀ r c : Fin l.side, r ≠ c → ∀ i : Fin 61,
      let p := assignment l.unit scramble (gridSelection l.unit l.superWidth (activeDepths l.side l.active)) alphabet
      (mem (l.masks + (r.val * l.side + c.val))).testBit i.val =
        choicesFor (scramble ++ sampleRows p) (stageAt i) c.succ r.succ) :
    let a := assignment l.unit scramble (gridSelection l.unit l.superWidth (activeDepths l.side l.active)) alphabet
    let grid := (GridJobs.jobs hd l.unit l.superWidth).flatMap (GridEmitter.wordFor l mem)
    let repair := RepairRAM.repairWord l.active l.superWidth (execute scramble solved) rank.symm (rank ∘ a)
    eval permutation grid =
      eval permutation (compileGrid l.unit l.superWidth (activeDepths l.side l.active)
        (choicesFor (scramble ++ sampleRows a))) ∧
      ((sampleRows a).length : ℝ) + (grid ++ repair).length ≤
        gridBudget l.side l.unit l.superWidth + 12688 * (l.side + 1) + 144 * l.side * l.superWidth := by
  let D := activeDepths l.side l.active
  let bs := gridSelection l.unit l.superWidth D
  let a := assignment l.unit scramble bs alphabet
  let sample := rank ∘ a
  let grid := (GridJobs.jobs hd l.unit l.superWidth).flatMap (GridEmitter.wordFor l mem)
  let repair := RepairRAM.repairWord l.active l.superWidth (execute scramble solved) rank.symm sample
  have hEq : rank.symm ∘ sample = a := funext (fun j => rank.symm_apply_apply (a j))
  have hroute' : ∀ r c : Fin l.side, r ≠ c → ∀ i : Fin 61,
      (mem (l.masks + (r.val * l.side + c.val))).testBit i.val =
        choicesFor (scramble ++ sampleRows (rank.symm ∘ sample)) (stageAt i) c.succ r.succ := by
    rw [hEq]
    exact hroute
  have hOver : (gridOverweight l.unit l.superWidth D (choicesFor (scramble ++ sampleRows a)) : ℝ) ≤
      61 * l.side ^ 2 * (4095 / 4096 : ℝ) ^ l.unit := by
    unfold a
    rw [assignment_eq _ _ _ (fun b hb => (gridSelection_valid D hb).1)]
    exact gridSelection_overweight_chooseRows hu alphabet hall D scramble
  have hG := GridEmitter.grid_action l hd hm hu hW scramble rank.symm sample mem hroute'
  have hLen := GridEmitter.grid_length l hd (by omega) hu hW scramble rank.symm sample mem hroute'
    (by rw [hEq]; exact hOver)
  rw [hEq] at hG hLen
  have hR : repair.length ≤ 144 * (l.side * l.superWidth) := RepairRAM.repairWord_length_le hW _ _ _
  change _ = _ ∧ ((sampleRows a).length : ℝ) + (grid ++ repair).length ≤ _
  refine ⟨hG, ?_⟩
  have hRep : (repair.length : ℝ) ≤ 144 * (l.side * l.superWidth) := by exact_mod_cast hR
  simp only [List.length_append, Nat.cast_add]
  linarith

def timeCoeff : ℕ := 5544 * letters ^ 2 + DepthPass.sweepTimeConstant + 1975550

theorem time_le (l : Layout) (hd : l.active ≤ l.side) (hu : 0 < l.unit) (hW : 0 < l.width)
    (hSort : gridSortTime l.unit l.width (activeDepths l.side l.active) ≤ 447801 * (l.side + 1) ^ 2) :
    time l hd ≤ timeCoeff * (l.side + 1) ^ 2 := by
  have hg := GridJobs.time_sum_le hd hu hW
  change gridTime l hd ≤ gridSortTime l.unit l.width (activeDepths l.side l.active) + _ at hg
  have hc := ChooseRoutesRAM.time_le l.side
  have hm : l.side * l.side ≤ (l.side + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hsmall : 7 ≤ 7 * (l.side + 1) ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
  unfold time timeCoeff
  simp only [Nat.add_mul, pow_two] at hc hSort hg hm hsmall ⊢
  omega

theorem even_word {m u W : ℕ} (hm : 2 ≤ m) (hu : 0 < u) (q : List (Move m))
    (a : Fin m → EvenWires) (rank : EvenWires ≃ Fin letters) (grid : List (Move m))
    (hExceptional : ∀ (d : Fin m) (s : Sticker m), OneDepth d.succ s → execute q solved s = solved s)
    (hGrid : eval permutation grid =
      eval permutation (compileGrid u W (activeDepths m m) (choicesFor (q ++ sampleRows a)))) :
    let repair := RepairRAM.repairWord m W (execute q solved) rank.symm (rank ∘ a)
    Solves (sampleRows a ++ (grid ++ repair)) (execute q solved) := by
  let prepared := execute (q ++ sampleRows a) solved
  let main := compileGrid u W (activeDepths m m) (choicesFor (q ++ sampleRows a))
  let repair := RepairRAM.repairWord m W (execute q solved) rank.symm (rank ∘ a)
  have cat (v w : List (Move m)) (s : State m) : execute (v ++ w) s = execute w (execute v s) :=
    (centerGrid m faceIndex).execute_append v w s
  have hAlphabet : rank.symm ∘ (rank ∘ a) = a := funext fun j => rank.symm_apply_apply (a j)
  have hSolve := RepairRAM.solves hm hu (d := m) (W := W) q rank.symm (rank ∘ a) prepared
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

end Rubik.Cube.Slotnet61.CoreRAM
