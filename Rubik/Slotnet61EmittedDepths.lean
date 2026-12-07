module

public import Rubik.Slotnet61GridAction
public import Rubik.Slotnet61RepairRAM
import Mathlib.Tactic

/-! The physical emitter uses only outer layers and active interior depths. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Slotnet59 StripEmission RunEmission GridStep

private theorem batch_depth {m : ℕ} (d : Fin m) (rows cols : List (Fin (m + 1)))
    (hr : d.succ ∉ rows) (hc : d.succ ∉ cols) (word : List (Move 2)) :
    ∀ v ∈ batchWord rows cols word, v.2.1.1 ≠ d.succ := by
  intro v hv
  obtain ⟨⟨a, ⟨j, b⟩, t⟩, _, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  change i ∈ depthsFor rows cols j at hi
  change i ≠ d.succ
  fin_cases j
  · simp only [depthsFor, List.mem_singleton] at hi
    exact hi ▸ d.succ_ne_zero.symm
  · exact fun h => hr (h ▸ hi)
  · exact fun h => hc (h ▸ hi)

theorem GridEmitter.avoidsFor (cfg : Parameters) (l : GridStep.Layout) (hd : l.active ≤ l.side) (hW : 0 < l.superWidth)
    (mem : ℕ → ℕ) (d : Fin l.side) (hinactive : l.active ≤ d.val) :
    ∀ v ∈ (GridJobs.jobsFor hd cfg.width l.superWidth).flatMap (GridEmitter.jobWord cfg l mem),
      v.2.1.1 ≠ d.succ := by
  have hcols (k : ℕ) : d ∉ BlockRecords.outside l.side l.active l.superWidth k := by
    intro h
    have hf := (List.mem_filter.mp h).2
    simp only [decide_eq_true_eq] at hf
    exact (Nat.not_lt.mpr hinactive) hf.1
  intro v hv
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp hv
  cases ht : j.task with
  | pad =>
    simp only [GridEmitter.jobWord, ht, padWordFor] at h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact fun he => hcols j.strip ((Fin.succ_injective _ he) ▸ hc)
  | block b frame =>
    have hb := GridJobs.block_memFor hd cfg.width l.superWidth hj ht
    let rows := rowInterval b.fit
    let keys := GridEmitter.keysFor l mem j.stage j.strip b
    let t := SlotnetColumnFrame.framedStage (cfg.stage j.stage) frame
    change v ∈ GridEmitter.jobWord cfg l mem j at h
    simp only [GridEmitter.jobWord, ht] at h
    change v ∈ blockMoves rows t keys at h
    have hrow : d.succ ∉ allRows rows := by
      rw [show allRows rows = b.rows from (intervalRows_eq b.fit).symm]
      intro hd'
      have ha := (stripBlocks_member hd hW _ _ b hb d hd').1
      exact (Nat.not_lt.mpr hinactive) (by simpa [activeDepths] using ha)
    simp only [blockMoves, List.mem_append] at h
    rcases h with (h | h) | h
    · exact batch_depth d _ [] hrow (by simp) _ v h
    · obtain ⟨r, hr, hv⟩ := List.mem_flatMap.mp h
      apply batch_depth d _ _ _ _ _ v hv
      · intro hm
        apply hrow
        obtain ⟨i, hi, _⟩ := (mem_maskRows _ _ _).mp ((mem_depthList _ _).mp hm)
        exact (mem_depthList _ _).mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
      · intro hm
        obtain ⟨x, hx, hk⟩ := (mem_columns _ _).mp ((mem_depthList _ _).mp hm)
        have hx' : x ∈ keys := by
          rw [← runs_flatten l.side keys]
          exact List.mem_flatMap.mpr ⟨r, hr, hx⟩
        have hp := (GridEmitter.keysFor_spec l mem j.stage j.strip b).1
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hx')
        rw [stripRecord_column] at hk
        exact hcols j.strip ((Fin.ext hk : c = d) ▸ hc)
    · exact batch_depth d _ [] hrow (by simp) _ v h

theorem GridEmitter.avoids (l : GridStep.Layout) (hd : l.active ≤ l.side) (hW : 0 < l.superWidth)
    (mem : ℕ → ℕ) (d : Fin l.side) (hinactive : l.active ≤ d.val) :
    ∀ v ∈ (GridJobs.jobs hd l.unit l.superWidth).flatMap (GridEmitter.wordFor l mem),
      v.2.1.1 ≠ d.succ :=
  GridEmitter.avoidsFor (GridStep.standardParameters l.unit) l hd hW mem d hinactive

theorem RepairRAM.avoids {m d W : ℕ} (q : State m) (alphabet : Fin IntegerScores.letters → EvenWires)
    (sample : Fin m → Fin IntegerScores.letters) (i : Fin m) (hi : d ≤ i.val) :
    ∀ v ∈ repairWord d W q alphabet sample, v.2.1.1 ≠ i.succ := by
  intro v hv
  obtain ⟨p, hp, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨_, _, ha, hb⟩ := pair_shape (mem_pairList.mp hp)
  obtain ⟨⟨a, ⟨j, b⟩, t⟩, _, rfl⟩ := List.mem_map.mp hv
  change instantiateDepth p.1.succ p.2.succ j ≠ i.succ
  fin_cases j
  · exact i.succ_ne_zero.symm
  · intro he
    have h : p.1.val = i.val := congrArg Fin.val (Fin.succ_injective _ he)
    omega
  · intro he
    have h : p.2.val = i.val := congrArg Fin.val (Fin.succ_injective _ he)
    omega

end Rubik.Cube.Slotnet61
