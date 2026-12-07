module

public import Rubik.Slotnet61GridStep
public import Rubik.RAMRegisterHeader
import Mathlib.Tactic

/-! Fixed-width emission headers share a layout across block and padding jobs. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridHeaders

open Cslib.WordRAM GridStep

def registers : List (Fin 100) :=
  (List.finRange 100).filter fun r => decide ((r.val < 95 ∧ r ≠ output) ∨ r = tag)

theorem registers_nodup : registers.Nodup := (List.nodup_finRange _).filter _

theorem registers_length : registers.length ≤ 100 :=
  (List.length_filter_le ..).trans_eq List.length_finRange

theorem registers_pos : 0 < registers.length := by
  have h : tag ∈ registers := by simp [registers]
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem h)

theorem registers_safe : ∀ r ∈ registers, r ≠ cursor ∧ r ≠ one := by decide

theorem limit_notMem : limit ∉ registers := by decide
theorem output_notMem : output ∉ registers := by decide

def usedFields (l : Layout) (job : GridJobs.Job l.side) : List (Fin 100 × ℕ) :=
  match job.task with
  | .block b frame => blockFields l job.stage job.strip b.first b.height frame
  | .pad => padFields l job.stage job.strip

theorem usedFields_valid (l : Layout) (job : GridJobs.Job l.side) :
    ((usedFields l job).map Prod.fst).Nodup ∧ ∀ p ∈ usedFields l job, p.1 ∈ registers := by
  obtain ⟨k, i, task⟩ := job
  cases task with
  | block b j =>
    have he : (blockFields l i k b.first b.height j).map Prod.fst =
        (blockFields ⟨0, 0, 0, 0, 0, 0, 0⟩ 0 0 0 0 0).map Prod.fst := rfl
    have hd : ((blockFields ⟨0, 0, 0, 0, 0, 0, 0⟩ 0 0 0 0 0).map Prod.fst).Nodup := by decide
    have hmem : ∀ p ∈ (blockFields ⟨0, 0, 0, 0, 0, 0, 0⟩ 0 0 0 0 0).map Prod.fst,
        p ∈ registers := by decide
    exact ⟨he ▸ hd, fun _ hp => hmem _ (he ▸ List.mem_map_of_mem hp)⟩
  | pad =>
    have he : (padFields l i k).map Prod.fst = (padFields ⟨0, 0, 0, 0, 0, 0, 0⟩ 0 0).map Prod.fst := rfl
    have hd : ((padFields ⟨0, 0, 0, 0, 0, 0, 0⟩ 0 0).map Prod.fst).Nodup := by decide
    have hmem : ∀ p ∈ (padFields ⟨0, 0, 0, 0, 0, 0, 0⟩ 0 0).map Prod.fst,
        p ∈ registers := by decide
    exact ⟨he ▸ hd, fun _ hp => hmem _ (he ▸ List.mem_map_of_mem hp)⟩

def value (fields : List (Fin 100 × ℕ)) (r : Fin 100) : ℕ :=
  ((fields.find? fun p => p.1 == r).map Prod.snd).getD 0

private theorem value_eq (fields : List (Fin 100 × ℕ)) (hnd : (fields.map Prod.fst).Nodup)
    (p : Fin 100 × ℕ) (hp : p ∈ fields) : value fields p.1 = p.2 := by
  induction fields with
  | nil => simp at hp
  | cons a fields ih =>
    obtain ⟨hne, hnd'⟩ := List.nodup_cons.mp (show (a.1 :: fields.map Prod.fst).Nodup from hnd)
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [value]
    · have he : a.1 ≠ p.1 := fun h => hne (h ▸ List.mem_map_of_mem hp)
      simpa only [value, List.find?_cons, beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ite_false] using ih hnd' hp

def fields (l : Layout) (job : GridJobs.Job l.side) : List (Fin 100 × ℕ) :=
  registers.map fun r => (r, value (usedFields l job) r)

theorem fields_registers (l : Layout) (job : GridJobs.Job l.side) : (fields l job).map Prod.fst = registers := by
  simp only [fields, List.map_map, Function.comp_def]
  exact List.map_id _

theorem usedFields_mem (l : Layout) (job : GridJobs.Job l.side) {p : Fin 100 × ℕ}
    (hp : p ∈ usedFields l job) : p ∈ fields l job := by
  have ⟨hn, hr⟩ := usedFields_valid l job
  exact List.mem_map.mpr ⟨p.1, hr _ hp, Prod.ext rfl (value_eq _ hn p hp)⟩

def code : Code .standard 100 := RAMRegisterHeader.stream cursor limit one registers GridStep.code

def usedFieldsFor (cfg : Parameters) (l : Layout) (job : GridJobs.Job l.side) : List (Fin 100 × ℕ) :=
  match job.task with
  | .block b frame => blockFieldsFor cfg l job.stage job.strip b.first b.height frame
  | .pad => padFieldsFor cfg l job.stage job.strip

theorem usedFieldsFor_registers (cfg : Parameters) (l : Layout) (job : GridJobs.Job l.side) :
    (usedFieldsFor cfg l job).map Prod.fst = (usedFields l job).map Prod.fst := by
  obtain ⟨k, i, task⟩ := job
  cases task <;> rfl

def fieldsFor (cfg : Parameters) (l : Layout) (job : GridJobs.Job l.side) : List (Fin 100 × ℕ) :=
  registers.map fun r => (r, value (usedFieldsFor cfg l job) r)

theorem fieldsFor_registers (cfg : Parameters) (l : Layout) (job : GridJobs.Job l.side) :
    (fieldsFor cfg l job).map Prod.fst = registers := by
  simp only [fieldsFor, List.map_map, Function.comp_def]
  exact List.map_id _

theorem usedFieldsFor_mem (cfg : Parameters) (l : Layout) (job : GridJobs.Job l.side)
    {p : Fin 100 × ℕ} (hp : p ∈ usedFieldsFor cfg l job) : p ∈ fieldsFor cfg l job := by
  have ⟨hn, hr⟩ := usedFields_valid l job
  have he := usedFieldsFor_registers cfg l job
  have hr' : p.1 ∈ registers := by
    obtain ⟨q, hq, h⟩ := List.mem_map.mp (he ▸ List.mem_map_of_mem (f := Prod.fst) hp)
    exact h ▸ hr _ hq
  exact List.mem_map.mpr ⟨p.1, hr', Prod.ext rfl (value_eq _ (he ▸ hn) p hp)⟩

def codeFor (cfg : Parameters) : Code .standard 100 :=
  RAMRegisterHeader.stream cursor limit one registers (GridStep.codeFor cfg)

end Rubik.Cube.Slotnet61.GridHeaders
