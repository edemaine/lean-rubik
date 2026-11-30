module

public import Rubik.Slotnet61CoreCorrect
public import Rubik.Slotnet61EmittedDepths
public import Rubik.Slotnet61RepairCorrect
public import Rubik.Slotnet61OddBound
import Mathlib.Tactic

/-! Correctness of the emitted grid and repair words on padded odd cubes. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.CoreRAM

open IntegerScores

private theorem cat {m : ℕ} (a b : List (Move m)) (q : State m) :
    execute (a ++ b) q = execute b (execute a q) :=
  (centerGrid m faceIndex).execute_append a b q

theorem odd_word {m u W : ℕ} (hm : 0 < m) (hu : 0 < u) (hW : 0 < W)
    (q : List (Odd.Move m)) (a : Fin (m + 1) → EvenWires)
    (rank : EvenWires ≃ Fin letters) (grid : List (Move (m + 1)))
    (he : ∀ (d : Fin (m + 1)) (s : Odd.Sticker m), d ≠ 0 → Odd.LocalSticker d s →
      Odd.execute q Odd.solved s = Odd.solved s)
    (hg : eval permutation grid =
      eval permutation (compileGrid u W (activeDepths (m + 1) m)
        (choicesFor (q.flatMap Odd.expandMove ++ sampleRows a))))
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
  let main := compileGrid u W (activeDepths (m + 1) m) (choicesFor probe)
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
    have hs := RepairRAM.solves (by omega : 2 ≤ m + 1) hu (d := m) (W := W)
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

end Rubik.Cube.Slotnet61.CoreRAM
