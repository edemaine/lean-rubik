module

public import Rubik.Slotnet61GridIncidenceStep
public import Rubik.RAMDescriptorCost
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! A complete depth-incidence scan. It reads the generated grid headers and
packs the relevant block-column pairs into a contiguous stream. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridIncidenceScan

open Cslib.WordRAM GeometryEnumeration GridIncidenceFields IntegerScores

def advance : Code .standard 24 := ram[tmp ← #1; index ← index + tmp]

def step : Code .standard 24 := .seq read (.seq emit advance)

def code : Code .standard 24 := .loop (.lt index stop) step

def records {m d : ℕ} (hd : d ≤ m) (u W : ℕ) (j : Fin m) : List ℕ :=
  (GridJobs.jobs hd u W).flatMap (words d W j)

theorem records_eq {m d : ℕ} (hd : d ≤ m) (u W : ℕ) (j : Fin m) :
    records hd u W j = (blocks hd u W).flatMap (IncidenceVisit.words d W j) := by
  unfold records words
  rw [← blocks_eq_gridJobs hd u W]
  generalize GridJobs.jobs hd u W = jobs
  induction jobs with
  | nil => rfl
  | cons a as ih =>
    cases h : selectorBlock a <;> simp [h, ih]

theorem sum_columns {m d : ℕ} (hd : d ≤ m) (u W : ℕ) (j : Fin m) :
    ((GridJobs.jobs hd u W).map (columns d W j)).sum = (depthEntries hd u W j).length := by
  unfold depthEntries Block.atDepth
  simp only [List.length_flatMap, List.length_map]
  rw [← blocks_eq_gridJobs hd u W]
  generalize GridJobs.jobs hd u W = jobs
  induction jobs with
  | nil => rfl
  | cons a as ih =>
    cases h : selectorBlock a <;> simp [columns, h, ih]

theorem records_length {m d : ℕ} (hd : d ≤ m) (u W : ℕ) (j : Fin m) :
    (records hd u W j).length = 4 * (depthEntries hd u W j).length := by
  rw [records_eq, depthEntries, List.length_flatMap, List.length_flatMap, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [Block.atDepth, List.length_map, IncidenceVisit.words]
  exact (RAMDescriptorWriter.records_length (s := 4) (b.columnsAt d W j)
    (fun c : Fin m => IncidenceWriter.row b c.val) (fun _ => rfl)).trans (Nat.mul_comm ..)

structure Registers (x : Data 24) (l : GridStep.Layout) (j : Fin l.side) (base n : ℕ) : Prop where
  act : x.regs active = l.active
  dep : x.regs depth = j.val
  wid : x.regs width = l.superWidth
  src : x.regs source = base
  len : x.regs stop = n
  c0 : x.regs zero = 0
  c31 : x.regs thirtyone = 31
  sep : x.regs spacing = stride

private theorem Registers.frame {x y : Data 24} {l : GridStep.Layout} {j : Fin l.side} {base n : ℕ}
    (h : Registers x l j base n)
    (hf : ∀ i, i = active ∨ i = depth ∨ i = width ∨ i = source ∨ i = stop ∨ i = zero ∨
      i = thirtyone ∨ i = spacing → y.regs i = x.regs i) : Registers y l j base n := by
  constructor
  · exact (hf _ (by simp)).trans h.act
  · exact (hf _ (by simp)).trans h.dep
  · exact (hf _ (by simp)).trans h.wid
  · exact (hf _ (by simp)).trans h.src
  · exact (hf _ (by simp)).trans h.len
  · exact (hf _ (by simp)).trans h.c0
  · exact (hf _ (by simp)).trans h.c31
  · exact (hf _ (by simp)).trans h.sep

set_option maxHeartbeats 900000 in
private theorem step_exec {w base n k : ℕ} (l : GridStep.Layout) (j : Fin l.side) (job : GridJobs.Job l.side)
    (x : Data 24) (h : Registers x l j base n) (hk : x.regs index = k) (hd : l.active ≤ l.side)
    (hW : 0 < l.superWidth) (hk' : job.strip ≤ l.side / l.superWidth)
    (hw : Fits w (l.side + l.superWidth)) (hp : Fits w (base + k * stride + stride))
    (hnext : Fits w (k + 1))
    (hdata : Block.HoldsList (base + k * stride) ((GridHeaders.fields l job).map Prod.snd) x.mem)
    (hspace : Fits w (x.regs dest + (words l.active l.superWidth j job).length)) :
    ∃ y, ExecWithin w step x y (70 + 15 * columns l.active l.superWidth j job) ∧
      Registers y l j base n ∧ y.regs index = k + 1 ∧
      y.regs dest = x.regs dest + (words l.active l.superWidth j job).length ∧
      Block.HoldsList (x.regs dest) (words l.active l.superWidth j job) y.mem ∧
      ∀ a, a < x.regs dest ∨ x.regs dest + (words l.active l.superWidth j job).length ≤ a →
        y.mem a = x.mem a := by
  obtain ⟨p, hp', hpm, hp1, hph, hps, hpf, hpk, hpr⟩ := read_exec x hk h.src h.sep hp
  have hpreg (r : Fin 24) (hr : Kept r)
      (hne : r ≠ record) (hne' : r ≠ tmp) : p.regs r = x.regs r := by
    rcases hr with rfl | rfl | rfl | hr
    · exact hpr _ hne hne' (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hpr _ hne hne' (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hpr _ hne hne' (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hn (r' : Fin 24) (h : r'.val < 16) : r ≠ r' := by
        intro he
        have e := congrArg Fin.val he
        have := hr.1
        omega
      exact hpr _ hne hne' (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide))
        (hn _ (by decide)) (hn _ (by decide))
  have hpd : p.regs dest = x.regs dest :=
    hpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨z, hz, hres⟩ := emit_exec l j job p hd hW hk' hw (hpm.symm ▸ hdata)
    ((hpreg _ (.inl rfl) (by decide) (by decide)).trans h.act)
    ((hpreg _ (.inr (.inl rfl)) (by decide) (by decide)).trans h.dep)
    ((hpreg _ (.inr (.inr (.inl rfl))) (by decide) (by decide)).trans h.wid) hp1
    ((hpreg _ (.inr (.inr (.inr (by decide)))) (by decide) (by decide)).trans h.c0)
    ((hpreg _ (.inr (.inr (.inr (by decide)))) (by decide) (by decide)).trans h.c31)
    (hpm.symm ▸ hph) (hpm.symm ▸ hps)
    (hp.of_le (by rw [stride_eq]; omega)) (hpm.symm ▸ hpf) (hpm.symm ▸ hpk) (hpd.symm ▸ hspace)
  let y := (z.set tmp 1).set index (k + 1)
  have hidx : z.regs index = k :=
    (hres.regs _ (.inr (.inr (.inr (by decide))))).trans
      ((hpreg _ (.inr (.inr (.inr (by decide)))) (by decide) (by decide)).trans hk)
  have hadvance : ExecWithin w advance z y 2 := by
    have hf : Fits w 1 := hnext.of_le (by omega)
    ram_eval [advance, y, hf, hidx, hnext]
  refine ⟨y, (hp'.seq (hz.seq hadvance)).mono (by omega), h.frame ?_, Data.set_regs_self .., ?_, ?_, ?_⟩
  · intro r hr
    have hk : Kept r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold Kept; decide)
    obtain ⟨hn₁, hn₂, hn₃⟩ : r ≠ index ∧ r ≠ tmp ∧ r ≠ record := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (Data.set_regs_of_ne hn₁ _).trans ((Data.set_regs_of_ne hn₂ _).trans
      ((hres.regs _ hk).trans (hpreg _ hk hn₃ hn₂)))
  · exact (Data.set_regs_of_ne (by decide) _).trans
      ((Data.set_regs_of_ne (by decide) _).trans (hres.destVal.trans (congrArg (· + _) hpd)))
  · exact hpd ▸ hres.data
  · intro a ha
    exact (hres.memory a (hpd.symm ▸ ha)).trans (congrFun hpm a)

set_option maxHeartbeats 1000000 in
/-- Scan the complete grid header array in linear time for one depth. -/
theorem exec {w base out : ℕ} (l : GridStep.Layout) (hd : l.active ≤ l.side)
    (hu : 0 < l.unit) (hW : 0 < l.superWidth) (j : Fin l.side) (x : Data 24)
    (hreg : Registers x l j base (GridJobs.jobs hd l.unit l.superWidth).length)
    (hi : x.regs index = 0) (ho : x.regs dest = out)
    (hbound : Fits w (l.side + l.superWidth))
    (hsep : base + (GridJobs.jobs hd l.unit l.superWidth).length * stride ≤ out)
    (hspace : Fits w (out + 88 * l.side))
    (hheaders : ∀ k : Fin (GridJobs.jobs hd l.unit l.superWidth).length,
      Block.HoldsList (base + k.val * stride)
        ((GridHeaders.fields l ((GridJobs.jobs hd l.unit l.superWidth).get k)).map Prod.snd) x.mem) :
    let ws := records hd l.unit l.superWidth j
    ∃ y, ExecWithin w code x y (22292 * (l.side + 1)) ∧
      y.regs dest = out + ws.length ∧ Block.HoldsList out ws y.mem ∧
      ∀ a, a < out ∨ out + ws.length ≤ a → y.mem a = x.mem a := by
  intro ws
  let d := l.active
  let W := l.superWidth
  let jobs := GridJobs.jobs hd l.unit W
  change base + jobs.length * stride ≤ out at hsep
  let getWords (k : ℕ) := (jobs[k]?).elim [] (words d W j)
  let charge (job : GridJobs.Job l.side) := 72 + 15 * columns d W j job
  let cost (k : ℕ) := (jobs[k]?).elim 0 (fun job => 70 + 15 * columns d W j job)
  let rest (k : ℕ) := ((jobs.drop k).map charge).sum
  let R (y : Data 24) := Registers y l j base jobs.length ∧ ∀ k : Fin jobs.length,
    Block.HoldsList (base + k.val * stride) ((GridHeaders.fields l (jobs.get k)).map Prod.snd) y.mem
  have hpre : ∀ k ≤ jobs.length,
      (List.range k).flatMap getWords = (jobs.take k).flatMap (words d W j) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hkn : k < jobs.length := hk
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (Nat.le_of_lt hkn),
        List.take_succ_eq_append_getElem hkn, List.flatMap_append, List.flatMap_singleton]
      simp only [getWords, List.getElem?_eq_getElem hkn, Option.elim_some]
  have hlen : ws.length ≤ 88 * l.side := by
    change (records hd l.unit W j).length ≤ _
    rw [records_length, depthEntries_eq hd l.unit hW]
    change 4 * (adjacent (gridSelection l.unit W (activeDepths l.side d)) j).length ≤ _
    have ha := gridAdjacent_length_le hu (activeDepths l.side d) j (W := W)
    omega
  have ht : ∀ k < jobs.length, cost k + 2 + rest (k + 1) ≤ rest k := by
    intro k hk
    simp only [cost, List.getElem?_eq_getElem hk, Option.elim_some]
    unfold rest
    conv_rhs => rw [List.drop_eq_getElem_cons hk, List.map_cons, List.sum_cons]
    unfold charge
    omega
  have hstep (y : Data 24) (hy : R y) (hk : y.regs index < jobs.length)
      (hp : y.regs dest = out + ((List.range (y.regs index)).flatMap getWords).length) :
      let k := y.regs index
      let p := y.regs dest
      ∃ z, ExecWithin w step y z (cost k) ∧ R z ∧ z.regs index = k + 1 ∧
        z.regs dest = p + (getWords k).length ∧ Block.HoldsList p (getWords k) z.mem ∧
        ∀ a, a < p ∨ p + (getWords k).length ≤ a → z.mem a = y.mem a := by
    let k := y.regs index
    change k < jobs.length at hk
    change y.regs dest = out + ((List.range k).flatMap getWords).length at hp
    let job := jobs[k]
    have he : getWords k = words d W j job := by
      simp only [getWords, List.getElem?_eq_getElem hk, Option.elim_some, job]
    have hcost : cost k = 70 + 15 * columns d W j job := by
      simp only [cost, List.getElem?_eq_getElem hk, Option.elim_some, job]
    have hcap : Fits w (base + k * stride + stride) := hspace.of_le (by
      have h := Nat.mul_le_mul_right stride hk
      rw [Nat.succ_mul] at h
      omega)
    have hnext : Fits w (k + 1) := hcap.of_le (by rw [stride_eq]; omega)
    have hwrite : Fits w (y.regs dest + (words d W j job).length) := hspace.of_le (by
      rw [← he, hp]
      have hsum : ((List.range k).flatMap getWords).length + (getWords k).length ≤ ws.length := by
        have heq := hpre (k + 1) hk
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at heq
        rw [← List.length_append, heq]
        change ((jobs.take (k + 1)).flatMap (words d W j)).length ≤ (jobs.flatMap (words d W j)).length
        exact ((List.take_sublist _ _).flatMap _).length_le
      omega)
    obtain ⟨z, hz, hzr, hzi, hzd, hzm, hzf⟩ := step_exec l j job y hy.1 rfl hd hW
      (strip_le hd l.unit W (List.getElem_mem hk)) hbound hcap hnext (hy.2 ⟨k, hk⟩) hwrite
    refine ⟨z, ?_, ⟨hzr, ?_⟩, hzi, ?_, ?_, ?_⟩
    · change ExecWithin w step y z (cost k)
      rw [hcost]
      exact hz
    · intro i
      apply (hy.2 i).frame
      intro a hlo hhi
      apply hzf a
      left
      have hl : ((GridHeaders.fields l (jobs.get i)).map Prod.snd).length = stride := by
        simp only [GridHeaders.fields, List.length_map, stride]
      rw [hl, Nat.add_assoc, ← Nat.succ_mul] at hhi
      have hmul := Nat.mul_le_mul_right stride i.isLt
      rw [hp]
      omega
    · change z.regs dest = y.regs dest + (getWords k).length
      rw [he]
      exact hzd
    · change Block.HoldsList (y.regs dest) (getWords k) z.mem
      rw [he]
      exact hzm
    · change ∀ a, a < y.regs dest ∨ y.regs dest + (getWords k).length ≤ a → z.mem a = y.mem a
      rw [he]
      exact hzf
  obtain ⟨y, hy, _, _, hyd, hym, hyf⟩ := RAMDescriptorWriter.stream_exec_cost index stop dest step
    getWords R cost rest x ⟨hreg, hheaders⟩ hi ho (fun _ h => h.1.len) ht hstep
  have he : (List.range jobs.length).flatMap getWords = ws := by
    rw [hpre _ le_rfl, List.take_length]
    rfl
  rw [he] at hyd hym hyf
  have htime : rest 0 + 2 ≤ 22292 * (l.side + 1) := by
    simp only [rest, List.drop_zero, charge, List.sum_map_add, List.sum_map_mul_left]
    have hcon : (jobs.map fun _ => (72 : ℕ)).sum = 72 * jobs.length := by simp [Nat.mul_comm]
    rw [hcon]
    have hjobs : jobs.length ≤ 305 * (l.side + 1) := gridJobs_length_le hd l.unit hW
    have hc : (jobs.map (columns d W j)).sum ≤ 22 * l.side := by
      rw [sum_columns hd l.unit W j, depthEntries_eq hd l.unit hW]
      exact gridAdjacent_length_le hu _ _
    omega
  exact ⟨y, hy.mono htime, hyd, hym, hyf⟩

def stepFor (mask : ℕ) : Code .standard 24 := .seq read (.seq (emitFor mask) advance)

def codeFor (mask : ℕ) : Code .standard 24 := .loop (.lt index stop) (stepFor mask)

def recordsFor (stages : List (Fin 61)) {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) (W : ℕ) (j : Fin m) : List ℕ :=
  (GridJobs.jobsFor hd width W).flatMap (wordsFor stages d W j)

theorem records_eqFor (stages : List (Fin 61))
    (hstages : ((List.finRange 61).filter fun i => decide (i ∈ stages)) = stages) {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) (W : ℕ) (j : Fin m) :
    recordsFor stages hd width W j = (blocksFor stages hd width W).flatMap (IncidenceVisit.words d W j) := by
  unfold recordsFor wordsFor
  rw [← blocks_eq_gridJobsFor stages hstages hd width W]
  generalize GridJobs.jobsFor hd width W = jobs
  induction jobs with
  | nil => rfl
  | cons a as ih =>
    cases h : selectorBlockFor stages a <;> simp [h, ih]

theorem sum_columnsFor (stages : List (Fin 61))
    (hstages : ((List.finRange 61).filter fun i => decide (i ∈ stages)) = stages) {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) (W : ℕ) (j : Fin m) :
    ((GridJobs.jobsFor hd width W).map (columnsFor stages d W j)).sum = (depthEntriesFor stages hd width W j).length := by
  unfold depthEntriesFor Block.atDepth
  simp only [List.length_flatMap, List.length_map]
  rw [← blocks_eq_gridJobsFor stages hstages hd width W]
  generalize GridJobs.jobsFor hd width W = jobs
  induction jobs with
  | nil => rfl
  | cons a as ih =>
    cases h : selectorBlockFor stages a <;> simp [columnsFor, h, ih]

theorem records_lengthFor (stages : List (Fin 61))
    (hstages : ((List.finRange 61).filter fun i => decide (i ∈ stages)) = stages) {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) (W : ℕ) (j : Fin m) :
    (recordsFor stages hd width W j).length = 4 * (depthEntriesFor stages hd width W j).length := by
  rw [records_eqFor stages hstages, depthEntriesFor, List.length_flatMap, List.length_flatMap, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [Block.atDepth, List.length_map, IncidenceVisit.words]
  exact (RAMDescriptorWriter.records_length (s := 4) (b.columnsAt d W j)
    (fun c : Fin m => IncidenceWriter.row b c.val) (fun _ => rfl)).trans (Nat.mul_comm ..)

set_option maxHeartbeats 900000 in
private theorem step_execFor {w base n k mask : ℕ} (cfg : GridStep.Parameters)
    (stages : List (Fin 61)) (hselect : ∀ i : Fin 61, i ∈ stages ↔ mask.testBit i.val = true)
    (hmask : Fits w mask) (l : GridStep.Layout) (j : Fin l.side) (job : GridJobs.Job l.side)
    (x : Data 24) (h : Registers x l j base n) (hk : x.regs index = k) (hd : l.active ≤ l.side)
    (hW : 0 < l.superWidth) (hk' : job.strip ≤ l.side / l.superWidth)
    (hw : Fits w (l.side + l.superWidth)) (hp : Fits w (base + k * stride + stride))
    (hnext : Fits w (k + 1))
    (hdata : Block.HoldsList (base + k * stride) ((GridHeaders.fieldsFor cfg l job).map Prod.snd) x.mem)
    (hspace : Fits w (x.regs dest + (wordsFor stages l.active l.superWidth j job).length)) :
    ∃ y, ExecWithin w (stepFor mask) x y (70 + 15 * columnsFor stages l.active l.superWidth j job) ∧
      Registers y l j base n ∧ y.regs index = k + 1 ∧
      y.regs dest = x.regs dest + (wordsFor stages l.active l.superWidth j job).length ∧
      Block.HoldsList (x.regs dest) (wordsFor stages l.active l.superWidth j job) y.mem ∧
      ∀ a, a < x.regs dest ∨ x.regs dest + (wordsFor stages l.active l.superWidth j job).length ≤ a →
        y.mem a = x.mem a := by
  obtain ⟨p, hp', hpm, hp1, hph, hps, hpf, hpk, hpr⟩ := read_exec x hk h.src h.sep hp
  have hpreg (r : Fin 24) (hr : Kept r)
      (hne : r ≠ record) (hne' : r ≠ tmp) : p.regs r = x.regs r := by
    rcases hr with rfl | rfl | rfl | hr
    · exact hpr _ hne hne' (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hpr _ hne hne' (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hpr _ hne hne' (by decide) (by decide) (by decide) (by decide) (by decide)
    · have hn (r' : Fin 24) (h : r'.val < 16) : r ≠ r' := by
        intro he
        have e := congrArg Fin.val he
        have := hr.1
        omega
      exact hpr _ hne hne' (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide))
        (hn _ (by decide)) (hn _ (by decide))
  have hpd : p.regs dest = x.regs dest :=
    hpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨z, hz, hres⟩ := emit_execFor cfg stages hselect l j job p hd hW hk' hw (hpm.symm ▸ hdata)
    ((hpreg _ (.inl rfl) (by decide) (by decide)).trans h.act)
    ((hpreg _ (.inr (.inl rfl)) (by decide) (by decide)).trans h.dep)
    ((hpreg _ (.inr (.inr (.inl rfl))) (by decide) (by decide)).trans h.wid) hp1
    ((hpreg _ (.inr (.inr (.inr (by decide)))) (by decide) (by decide)).trans h.c0)
    hmask
    (hpm.symm ▸ hph) (hpm.symm ▸ hps)
    (hp.of_le (by rw [stride_eq]; omega)) (hpm.symm ▸ hpf) (hpm.symm ▸ hpk) (hpd.symm ▸ hspace)
  let y := (z.set tmp 1).set index (k + 1)
  have hidx : z.regs index = k :=
    (hres.regs _ (.inr (.inr (.inr (by decide))))).trans
      ((hpreg _ (.inr (.inr (.inr (by decide)))) (by decide) (by decide)).trans hk)
  have hadvance : ExecWithin w advance z y 2 := by
    have hf : Fits w 1 := hnext.of_le (by omega)
    ram_eval [advance, y, hf, hidx, hnext]
  refine ⟨y, (hp'.seq (hz.seq hadvance)).mono (by omega), h.frame ?_, Data.set_regs_self .., ?_, ?_, ?_⟩
  · intro r hr
    have hk : Kept r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold Kept; decide)
    obtain ⟨hn₁, hn₂, hn₃⟩ : r ≠ index ∧ r ≠ tmp ∧ r ≠ record := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (Data.set_regs_of_ne hn₁ _).trans ((Data.set_regs_of_ne hn₂ _).trans
      ((hres.regs _ hk).trans (hpreg _ hk hn₃ hn₂)))
  · exact (Data.set_regs_of_ne (by decide) _).trans
      ((Data.set_regs_of_ne (by decide) _).trans (hres.destVal.trans (congrArg (· + _) hpd)))
  · exact hpd ▸ hres.data
  · intro a ha
    exact (hres.memory a (hpd.symm ▸ ha)).trans (congrFun hpm a)

set_option maxHeartbeats 1000000 in
/-- Scan the complete grid header array in linear time for one depth. -/
theorem execFor {w base out mask : ℕ} (cfg : GridStep.Parameters) (stages : List (Fin 61))
    (hselect : ∀ i : Fin 61, i ∈ stages ↔ mask.testBit i.val = true) (hmask : Fits w mask)
    (hstages : ((List.finRange 61).filter fun i => decide (i ∈ stages)) = stages) (l : GridStep.Layout) (hd : l.active ≤ l.side)
    (hu : ∀ i, 0 < cfg.width i) (hW : 0 < l.superWidth) (j : Fin l.side) (x : Data 24)
    (hreg : Registers x l j base (GridJobs.jobsFor hd cfg.width l.superWidth).length)
    (hi : x.regs index = 0) (ho : x.regs dest = out)
    (hbound : Fits w (l.side + l.superWidth))
    (hsep : base + (GridJobs.jobsFor hd cfg.width l.superWidth).length * stride ≤ out)
    (hspace : Fits w (out + 488 * l.side))
    (hheaders : ∀ k : Fin (GridJobs.jobsFor hd cfg.width l.superWidth).length,
      Block.HoldsList (base + k.val * stride)
        ((GridHeaders.fieldsFor cfg l ((GridJobs.jobsFor hd cfg.width l.superWidth).get k)).map Prod.snd) x.mem) :
    let ws := recordsFor stages hd cfg.width l.superWidth j
    ∃ y, ExecWithin w (codeFor mask) x y (23792 * (l.side + 1)) ∧
      y.regs dest = out + ws.length ∧ Block.HoldsList out ws y.mem ∧
      ∀ a, a < out ∨ out + ws.length ≤ a → y.mem a = x.mem a := by
  intro ws
  let d := l.active
  let W := l.superWidth
  let jobs := GridJobs.jobsFor hd cfg.width W
  change base + jobs.length * stride ≤ out at hsep
  let getWords (k : ℕ) := (jobs[k]?).elim [] (wordsFor stages d W j)
  let charge (job : GridJobs.Job l.side) := 72 + 15 * columnsFor stages d W j job
  let cost (k : ℕ) := (jobs[k]?).elim 0 (fun job => 70 + 15 * columnsFor stages d W j job)
  let rest (k : ℕ) := ((jobs.drop k).map charge).sum
  let R (y : Data 24) := Registers y l j base jobs.length ∧ ∀ k : Fin jobs.length,
    Block.HoldsList (base + k.val * stride) ((GridHeaders.fieldsFor cfg l (jobs.get k)).map Prod.snd) y.mem
  have hpre : ∀ k ≤ jobs.length,
      (List.range k).flatMap getWords = (jobs.take k).flatMap (wordsFor stages d W j) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hkn : k < jobs.length := hk
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (Nat.le_of_lt hkn),
        List.take_succ_eq_append_getElem hkn, List.flatMap_append, List.flatMap_singleton]
      simp only [getWords, List.getElem?_eq_getElem hkn, Option.elim_some]
  have hlen : ws.length ≤ 488 * l.side := by
    change (recordsFor stages hd cfg.width W j).length ≤ _
    rw [records_lengthFor stages hstages, depthEntries_eqFor stages hd cfg.width hW]
    change 4 * (adjacent (gridSelectionFor stages cfg.width W (activeDepths l.side d)) j).length ≤ _
    have ha := gridAdjacent_length_leFor stages cfg.width hu (activeDepths l.side d) j (W := W)
    have hn : stages.length ≤ 61 := by
      rw [← hstages]
      exact (List.length_filter_le ..).trans_eq List.length_finRange
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 4 (ha.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hn)))
  have ht : ∀ k < jobs.length, cost k + 2 + rest (k + 1) ≤ rest k := by
    intro k hk
    simp only [cost, List.getElem?_eq_getElem hk, Option.elim_some]
    unfold rest
    conv_rhs => rw [List.drop_eq_getElem_cons hk, List.map_cons, List.sum_cons]
    unfold charge
    omega
  have hstep (y : Data 24) (hy : R y) (hk : y.regs index < jobs.length)
      (hp : y.regs dest = out + ((List.range (y.regs index)).flatMap getWords).length) :
      let k := y.regs index
      let p := y.regs dest
      ∃ z, ExecWithin w (stepFor mask) y z (cost k) ∧ R z ∧ z.regs index = k + 1 ∧
        z.regs dest = p + (getWords k).length ∧ Block.HoldsList p (getWords k) z.mem ∧
        ∀ a, a < p ∨ p + (getWords k).length ≤ a → z.mem a = y.mem a := by
    let k := y.regs index
    change k < jobs.length at hk
    change y.regs dest = out + ((List.range k).flatMap getWords).length at hp
    let job := jobs[k]
    have he : getWords k = wordsFor stages d W j job := by
      simp only [getWords, List.getElem?_eq_getElem hk, Option.elim_some, job]
    have hcost : cost k = 70 + 15 * columnsFor stages d W j job := by
      simp only [cost, List.getElem?_eq_getElem hk, Option.elim_some, job]
    have hcap : Fits w (base + k * stride + stride) := hspace.of_le (by
      have h := Nat.mul_le_mul_right stride hk
      rw [Nat.succ_mul] at h
      omega)
    have hnext : Fits w (k + 1) := hcap.of_le (by rw [stride_eq]; omega)
    have hwrite : Fits w (y.regs dest + (wordsFor stages d W j job).length) := hspace.of_le (by
      rw [← he, hp]
      have hsum : ((List.range k).flatMap getWords).length + (getWords k).length ≤ ws.length := by
        have heq := hpre (k + 1) hk
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at heq
        rw [← List.length_append, heq]
        change ((jobs.take (k + 1)).flatMap (wordsFor stages d W j)).length ≤ (jobs.flatMap (wordsFor stages d W j)).length
        exact ((List.take_sublist _ _).flatMap _).length_le
      omega)
    obtain ⟨z, hz, hzr, hzi, hzd, hzm, hzf⟩ := step_execFor cfg stages hselect hmask l j job y hy.1 rfl hd hW
      (strip_leFor hd cfg.width W (List.getElem_mem hk)) hbound hcap hnext (hy.2 ⟨k, hk⟩) hwrite
    refine ⟨z, ?_, ⟨hzr, ?_⟩, hzi, ?_, ?_, ?_⟩
    · change ExecWithin w (stepFor mask) y z (cost k)
      rw [hcost]
      exact hz
    · intro i
      apply (hy.2 i).frame
      intro a hlo hhi
      apply hzf a
      left
      have hl : ((GridHeaders.fieldsFor cfg l (jobs.get i)).map Prod.snd).length = stride := by
        simp only [GridHeaders.fieldsFor, List.length_map, stride]
      rw [hl, Nat.add_assoc, ← Nat.succ_mul] at hhi
      have hmul := Nat.mul_le_mul_right stride i.isLt
      rw [hp]
      omega
    · change z.regs dest = y.regs dest + (getWords k).length
      rw [he]
      exact hzd
    · change Block.HoldsList (y.regs dest) (getWords k) z.mem
      rw [he]
      exact hzm
    · change ∀ a, a < y.regs dest ∨ y.regs dest + (getWords k).length ≤ a → z.mem a = y.mem a
      rw [he]
      exact hzf
  obtain ⟨y, hy, _, _, hyd, hym, hyf⟩ := RAMDescriptorWriter.stream_exec_cost index stop dest (stepFor mask)
    getWords R cost rest x ⟨hreg, hheaders⟩ hi ho (fun _ h => h.1.len) ht hstep
  have he : (List.range jobs.length).flatMap getWords = ws := by
    rw [hpre _ le_rfl, List.take_length]
    rfl
  rw [he] at hyd hym hyf
  have htime : rest 0 + 2 ≤ 23792 * (l.side + 1) := by
    simp only [rest, List.drop_zero, charge, List.sum_map_add, List.sum_map_mul_left]
    have hcon : (jobs.map fun _ => (72 : ℕ)).sum = 72 * jobs.length := by simp [Nat.mul_comm]
    rw [hcon]
    have hjobs : jobs.length ≤ 305 * (l.side + 1) := gridJobs_length_leFor hd cfg.width hW
    have hc : (jobs.map (columnsFor stages d W j)).sum ≤ 122 * l.side := by
      rw [sum_columnsFor stages hstages hd cfg.width W j, depthEntries_eqFor stages hd cfg.width hW]
      have hn : stages.length ≤ 61 := by
        rw [← hstages]
        exact (List.length_filter_le ..).trans_eq List.length_finRange
      exact (gridAdjacent_length_leFor stages cfg.width hu _ _).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hn))
    omega
  exact ⟨y, hy.mono htime, hyd, hym, hyf⟩

end Rubik.Cube.Slotnet61.GridIncidenceScan
