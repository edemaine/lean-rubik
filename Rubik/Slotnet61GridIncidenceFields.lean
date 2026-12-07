module

public import Rubik.Slotnet61GridHeaders
public import Rubik.Slotnet61GeometryEnumeration
import Mathlib.Tactic

/-! Relate the input words of the incidence scan to the emitted grid
headers. Padding headers have a zero at the block-height offset. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridIncidenceFields

open Cslib.WordRAM GeometryEnumeration

def stride : ℕ := GridHeaders.registers.length
abbrev stageOffset : ℕ := 4
abbrev stripOffset : ℕ := 36
abbrev heightOffset : ℕ := 43
abbrev firstOffset : ℕ := 44

theorem stride_eq : stride = 95 := by decide

private theorem field {l : GridStep.Layout} {job : GridJobs.Job l.side} {base p : ℕ}
    {mem : ℕ → ℕ} {r : Fin 100} {value : ℕ} (hp : p < stride)
    (hr : GridHeaders.registers[p] = r)
    (hmem : Block.HoldsList base ((GridHeaders.fields l job).map Prod.snd) mem)
    (hval : (r, value) ∈ GridHeaders.usedFields l job) :
    mem (base + p) = value := by
  have h := GridHeaders.usedFields_mem l job hval
  obtain ⟨k, _, he⟩ := List.mem_map.mp h
  have h₁ : k = r := congrArg Prod.fst he
  have h₂ : GridHeaders.value (GridHeaders.usedFields l job) r = value := h₁ ▸ congrArg Prod.snd he
  have hb : p < ((GridHeaders.fields l job).map Prod.snd).length := by
    simpa only [GridHeaders.fields, List.length_map, stride] using hp
  have hv := hmem.get p hb
  simp only [GridHeaders.fields, List.getElem_map] at hv
  exact hv.trans ((congrArg (GridHeaders.value (GridHeaders.usedFields l job)) hr).trans h₂)

theorem pad_height {l : GridStep.Layout} {k base : ℕ} {i : Fin 61} {mem : ℕ → ℕ}
    (hmem : Block.HoldsList base
      ((GridHeaders.fields l ⟨k, i, .pad⟩).map Prod.snd) mem) :
    mem (base + heightOffset) = 0 := by
  have h := hmem.get heightOffset (by
    simp only [GridHeaders.fields, List.length_map]
    decide)
  change mem (base + heightOffset) =
    GridHeaders.value (GridStep.padFields l i k) GridHeaders.registers[heightOffset] at h
  exact h

set_option maxHeartbeats 1200000 in
theorem block_words {l : GridStep.Layout} {k frame base : ℕ} {i : Fin 61}
    {b : SubstripInterval l.side} {mem : ℕ → ℕ}
    (hmem : Block.HoldsList base
      ((GridHeaders.fields l ⟨k, i, .block b frame⟩).map Prod.snd) mem) :
    mem (base + heightOffset) = b.height ∧ mem (base + stageOffset) = i.val ∧
      mem (base + firstOffset) = b.first ∧ mem (base + stripOffset) = k := by
  let fs := GridStep.blockFields l i k b.first b.height frame
  refine ⟨field (r := GridStep.rowReg RunTurnsRAM.height) (by decide) rfl hmem ?_,
    field (r := GridStep.sortReg (StripRecordsRAM.Sorted.prepareBank
      (StripRecordsRAM.bank StripMaskRAM.stage))) (by decide) rfl hmem ?_,
    field (r := GridStep.rowReg RunTurnsRAM.firstRow) (by decide) rfl hmem ?_,
    field (r := GridStep.filterReg StripOutsideColumnsRAM.strip) (by decide) rfl hmem ?_⟩
  · exact List.getElem_mem (l := fs) (n := 21) (by change 21 < 34; decide)
  · exact List.getElem_mem (l := fs) (n := 6) (by change 6 < 34; decide)
  · exact List.getElem_mem (l := fs) (n := 22) (by change 22 < 34; decide)
  · exact List.getElem_mem (l := fs) (n := 19) (by change 19 < 34; decide)

theorem strip_le {m d : ℕ} (hd : d ≤ m) (u W : ℕ) {job : GridJobs.Job m}
    (hj : job ∈ GridJobs.jobs hd u W) : job.strip ≤ m / W := by
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp hj
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
  change job ∈ GridJobs.stageJobs hd u W k i at h
  have hstrip : job.strip = k := by
    simp only [GridJobs.stageJobs, List.mem_append, List.mem_map, List.mem_replicate] at h
    rcases h with h | ⟨_, rfl⟩
    · obtain ⟨_, _, rfl⟩ := h
      rfl
    · rfl
  rw [hstrip]
  exact Nat.le_of_lt_succ (List.mem_range.mp hk)

private theorem fieldFor (cfg : GridStep.Parameters) {l : GridStep.Layout} {job : GridJobs.Job l.side} {base p : ℕ}
    {mem : ℕ → ℕ} {r : Fin 100} {value : ℕ} (hp : p < stride)
    (hr : GridHeaders.registers[p] = r)
    (hmem : Block.HoldsList base ((GridHeaders.fieldsFor cfg l job).map Prod.snd) mem)
    (hval : (r, value) ∈ GridHeaders.usedFieldsFor cfg l job) :
    mem (base + p) = value := by
  have h := GridHeaders.usedFieldsFor_mem cfg l job hval
  obtain ⟨k, _, he⟩ := List.mem_map.mp h
  have h₁ : k = r := congrArg Prod.fst he
  have h₂ : GridHeaders.value (GridHeaders.usedFieldsFor cfg l job) r = value := h₁ ▸ congrArg Prod.snd he
  have hb : p < ((GridHeaders.fieldsFor cfg l job).map Prod.snd).length := by
    simpa only [GridHeaders.fieldsFor, List.length_map, stride] using hp
  have hv := hmem.get p hb
  simp only [GridHeaders.fieldsFor, List.getElem_map] at hv
  exact hv.trans ((congrArg (GridHeaders.value (GridHeaders.usedFieldsFor cfg l job)) hr).trans h₂)

theorem pad_heightFor (cfg : GridStep.Parameters) {l : GridStep.Layout} {k base : ℕ} {i : Fin 61} {mem : ℕ → ℕ}
    (hmem : Block.HoldsList base
      ((GridHeaders.fieldsFor cfg l ⟨k, i, .pad⟩).map Prod.snd) mem) :
    mem (base + heightOffset) = 0 := by
  have h := hmem.get heightOffset (by
    simp only [GridHeaders.fieldsFor, List.length_map]
    decide)
  change mem (base + heightOffset) =
    GridHeaders.value (GridStep.padFieldsFor cfg l i k) GridHeaders.registers[heightOffset] at h
  exact h

set_option maxHeartbeats 1200000 in
theorem block_wordsFor (cfg : GridStep.Parameters) {l : GridStep.Layout} {k frame base : ℕ} {i : Fin 61}
    {b : SubstripInterval l.side} {mem : ℕ → ℕ}
    (hmem : Block.HoldsList base
      ((GridHeaders.fieldsFor cfg l ⟨k, i, .block b frame⟩).map Prod.snd) mem) :
    mem (base + heightOffset) = b.height ∧ mem (base + stageOffset) = i.val ∧
      mem (base + firstOffset) = b.first ∧ mem (base + stripOffset) = k := by
  let fs := GridStep.blockFieldsFor cfg l i k b.first b.height frame
  refine ⟨fieldFor cfg (r := GridStep.rowReg RunTurnsRAM.height) (by decide) rfl hmem ?_,
    fieldFor cfg (r := GridStep.sortReg (StripRecordsRAM.Sorted.prepareBank
      (StripRecordsRAM.bank StripMaskRAM.stage))) (by decide) rfl hmem ?_,
    fieldFor cfg (r := GridStep.rowReg RunTurnsRAM.firstRow) (by decide) rfl hmem ?_,
    fieldFor cfg (r := GridStep.filterReg StripOutsideColumnsRAM.strip) (by decide) rfl hmem ?_⟩
  · exact List.getElem_mem (l := fs) (n := 21) (by change 21 < 34; decide)
  · exact List.getElem_mem (l := fs) (n := 6) (by change 6 < 34; decide)
  · exact List.getElem_mem (l := fs) (n := 22) (by change 22 < 34; decide)
  · exact List.getElem_mem (l := fs) (n := 19) (by change 19 < 34; decide)

theorem strip_leFor {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) (W : ℕ) {job : GridJobs.Job m}
    (hj : job ∈ GridJobs.jobsFor hd width W) : job.strip ≤ m / W := by
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp hj
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
  change job ∈ GridJobs.stageJobsFor hd width W k i at h
  have hstrip : job.strip = k := by
    simp only [GridJobs.stageJobsFor, List.mem_append, List.mem_map, List.mem_replicate] at h
    rcases h with h | ⟨_, rfl⟩
    · obtain ⟨_, _, rfl⟩ := h
      rfl
    · rfl
  rw [hstrip]
  exact Nat.le_of_lt_succ (List.mem_range.mp hk)

end Rubik.Cube.Slotnet61.GridIncidenceFields
