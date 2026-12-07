module

public import Rubik.Slotnet61GridHeaders
import Mathlib.Tactic

/-! Run the full emission schedule with one output cursor. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridEmitter

open Cslib.WordRAM GridStep GridHeaders

def wordFor (l : Layout) (mem : ℕ → ℕ) (job : GridJobs.Job l.side) : List (Move l.side) :=
  match job.task with
  | .block b frame => blockWord l job.stage job.strip frame b mem
  | .pad => padWord l job.stage job.strip

def room (l : Layout) (job : GridJobs.Job l.side) : ℕ :=
  match job.task with
  | .block b frame => SubstripRAM.room l.side b.height
      (SlotnetColumnFrame.framedStage (stageAt job.stage) frame)
  | .pad => l.active

def Frame (l : Layout) (out count : ℕ) (mem memory : ℕ → ℕ) : Prop :=
  ∀ a, (a < l.temp ∨ l.records + l.side ≤ a) → (a < out ∨ out + count ≤ a) →
    memory a = mem a

def prefixTime {m : ℕ} (u k : ℕ) (jobs : List (GridJobs.Job m)) : ℕ :=
  ((jobs.take k).map (GridJobs.time u)).sum

def remainingTime {m : ℕ} (u k : ℕ) (jobs : List (GridJobs.Job m)) : ℕ :=
  ((jobs.drop k).map (GridJobs.time u)).sum

theorem split_time {m u : ℕ} (jobs : List (GridJobs.Job m)) (k : ℕ) :
    prefixTime u k jobs + remainingTime u k jobs = remainingTime u 0 jobs := by
  rw [prefixTime, remainingTime, remainingTime, List.drop_zero,
    ← List.sum_append, ← List.map_append, List.take_append_drop]

theorem next_time {m u : ℕ} (jobs : List (GridJobs.Job m)) (k : Fin jobs.length) :
    remainingTime u k.val jobs = GridJobs.time u (jobs.get k) + remainingTime u (k.val + 1) jobs := by
  unfold remainingTime
  rw [List.drop_eq_getElem_cons k.isLt, List.map_cons, List.sum_cons]
  rfl

structure Space (w : ℕ) (l : Layout) (base desc jobCount total : ℕ) : Prop where
  masks : l.masks + (l.side + 1) * l.side ≤ l.temp
  temp : l.temp + 2 * l.side ≤ l.records
  records : l.records + l.side ≤ base
  header : desc + jobCount * registers.length ≤ l.temp
  output : Fits w (base + total)
  columns : Fits w (18 * (l.side + 1))
  tag : Fits w 245
  keys : ∀ i : Fin 61, GridJobs.bits l.side l.unit i < w

def jobWord (cfg : Parameters) (l : Layout) (mem : ℕ → ℕ) (job : GridJobs.Job l.side) : List (Move l.side) :=
  match job.task with
  | .block b frame => blockWordFor cfg l job.stage job.strip frame b mem
  | .pad => padWordFor cfg l job.stage job.strip

def jobRoom (cfg : Parameters) (l : Layout) (job : GridJobs.Job l.side) : ℕ :=
  match job.task with
  | .block b frame => SubstripRAM.room l.side b.height
      (SlotnetColumnFrame.framedStage (cfg.stage job.stage) frame)
  | .pad => l.active

theorem jobRoom_le (cfg : Parameters) (l : Layout) (job : GridJobs.Job l.side) (hd : l.active ≤ l.side) :
    jobRoom cfg l job ≤ GridJobs.timeFor cfg.width job := by
  obtain ⟨k, i, task⟩ := job
  cases task with
  | pad =>
    change l.active ≤ 11 * l.side + 1002
    omega
  | block b frame =>
    let t := SlotnetColumnFrame.framedStage (cfg.stage i) frame
    let h := b.height
    let m := l.side
    have hB : t.baseline.length ≤ 202 := cfg.baseline i frame
    have hK : (RunEmission.runTemplate t).length ≤ 105 := cfg.runTemplate i frame
    have htime : (1375 * h + 2473) * m + 5252 * (h + 1) + 12 + 1000 ≤
        SubstripRAM.cost m h (GridJobs.bitsFor m cfg.width i) + 1000 := by
      unfold SubstripRAM.cost
      omega
    change SubstripRAM.room m h t ≤ _
    calc
      _ ≤ 404 * (h + 1) + 105 * ((h + 2) * m) := Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hB)) (Nat.mul_le_mul_right _ hK)
      _ = 105 * (h + 2) * m + 404 * (h + 1) := by ring
      _ ≤ (1375 * h + 2473) * m + (5252 * (h + 1) + 12 + 1000) := Nat.add_le_add
        (Nat.mul_le_mul_right _ (by omega)) (by omega)
      _ ≤ _ := by simpa only [Nat.add_assoc, GridJobs.timeFor] using htime

theorem jobWord_congr (cfg : Parameters) (l : Layout) (job : GridJobs.Job l.side) {mem memory : ℕ → ℕ}
    (hf : ∀ addr, l.masks ≤ addr → addr < l.masks + l.side * l.side → memory addr = mem addr) :
    jobWord cfg l memory job = jobWord cfg l mem job := by
  obtain ⟨k, i, task⟩ := job
  cases task with
  | pad => rfl
  | block b j =>
    let start := l.masks + b.first * l.side
    have he : StripRecordsRAM.hit (rows := b.height) (cols := l.side) memory start i.val =
        StripRecordsRAM.hit (rows := b.height) (cols := l.side) mem start i.val := by
      funext r c
      unfold StripRecordsRAM.hit
      rw [hf _ (by dsimp [start]; omega)]
      have h₀ : b.first + r.val < l.side := by have := r.isLt; have := b.fit; omega
      have h₁ : (b.first + r.val + 1) * l.side ≤ l.side * l.side := Nat.mul_le_mul_right _ h₀
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at h₁
      have h₂ := c.isLt
      dsimp [start]
      omega
    simp only [jobWord, blockWordFor, SubstripRAM.sortedKeys, he, start]

theorem exec_jobFor (cfg : Parameters) {w : ℕ} (l : Layout) (job : GridJobs.Job l.side) (x : Data 100)
    (hm : 0 < l.side) (hd : l.active ≤ l.side)
    (hvalues : ∀ p ∈ fieldsFor cfg l job, x.regs p.1 = p.2)
    (hblock : ∀ b j, job.task = .block b j → BlockSpaceFor cfg l w job.stage b (x.regs output) j)
    (hpad : job.task = .pad → Fits w (x.regs output + l.active))
    (hcol : Fits w (18 * (l.active + 1))) (htag : Fits w 245)
    (hdata : ∀ a, l.masks ≤ a → a < l.masks + l.side * l.side → Fits w (x.mem a)) :
    let word := jobWord cfg l x.mem job
    let out := x.regs output
    ∃ y, ExecWithin w (GridStep.codeFor cfg) x y (GridJobs.timeFor cfg.width job - 265) ∧
      Block.HoldsList out (word.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs output = out + word.length ∧ word.length ≤ jobRoom cfg l job ∧
      y.regs cursor = x.regs cursor ∧ y.regs limit = x.regs limit ∧ y.regs one = x.regs one ∧
      Frame l out word.length x.mem y.mem := by
  have hv : ∀ p ∈ usedFieldsFor cfg l job, x.regs p.1 = p.2 := fun _ hp => hvalues _ (usedFieldsFor_mem cfg l job hp)
  obtain ⟨k, i, task⟩ := job
  cases task with
  | pad =>
    obtain ⟨y, hy, hw, hyout, hc, hn, h₁, hf⟩ := exec_padFor cfg l i k x hd hv (hpad rfl) hcol htag
    have hlen := congrArg List.length (padWord_encodedFor cfg l i k hd)
    simp only [List.length_map] at hlen
    refine ⟨y, hy.mono ?_, hw, hyout, hlen.le.trans (PaddingRAM.words_length_le ..), hc, hn, h₁,
      fun a _ ha => hf a ha⟩
    change 11 * l.side + 737 ≤ 11 * l.side + 1002 - 265
    omega
  | block b j =>
    obtain ⟨y, hy, hw, hyout, hlen, hc, hn, h₁, hf⟩ := exec_blockFor cfg l i k j b x hm (hblock b j rfl) hv hdata
    refine ⟨y, hy.mono ?_, hw, hyout, hlen, hc, hn, h₁, hf⟩
    change SubstripRAM.cost l.side b.height (GridJobs.bitsFor l.side cfg.width i) + 735 ≤
      SubstripRAM.cost l.side b.height (GridJobs.bitsFor l.side cfg.width i) + 1000 - 265
    omega

def prefixTimeFor {m : ℕ} (width : Fin 61 → ℕ) (k : ℕ) (jobs : List (GridJobs.Job m)) : ℕ :=
  ((jobs.take k).map (GridJobs.timeFor width)).sum

def remainingTimeFor {m : ℕ} (width : Fin 61 → ℕ) (k : ℕ) (jobs : List (GridJobs.Job m)) : ℕ :=
  ((jobs.drop k).map (GridJobs.timeFor width)).sum

theorem split_timeFor {m : ℕ} {width : Fin 61 → ℕ} (jobs : List (GridJobs.Job m)) (k : ℕ) :
    prefixTimeFor width k jobs + remainingTimeFor width k jobs = remainingTimeFor width 0 jobs := by
  rw [prefixTimeFor, remainingTimeFor, remainingTimeFor, List.drop_zero,
    ← List.sum_append, ← List.map_append, List.take_append_drop]

theorem next_timeFor {m : ℕ} {width : Fin 61 → ℕ} (jobs : List (GridJobs.Job m)) (k : Fin jobs.length) :
    remainingTimeFor width k.val jobs = GridJobs.timeFor width (jobs.get k) + remainingTimeFor width (k.val + 1) jobs := by
  unfold remainingTimeFor
  rw [List.drop_eq_getElem_cons k.isLt, List.map_cons, List.sum_cons]
  rfl

structure SpaceFor (cfg : Parameters) (w : ℕ) (l : Layout) (base desc jobCount total : ℕ) : Prop where
  masks : l.masks + (l.side + 1) * l.side ≤ l.temp
  temp : l.temp + 2 * l.side ≤ l.records
  records : l.records + l.side ≤ base
  header : desc + jobCount * registers.length ≤ l.temp
  output : Fits w (base + total)
  columns : Fits w (18 * (l.side + 1))
  tag : Fits w 245
  keys : ∀ i : Fin 61, GridJobs.bitsFor l.side cfg.width i < w

private theorem block_spaceFor (cfg : Parameters) {w base desc n total : ℕ} (l : Layout) (S : SpaceFor cfg w l base desc n total)
    (i : Fin 61) (b : SubstripInterval l.side) (out frame : ℕ)
    (h : b.height ≤ cfg.width i) (hout : base ≤ out)
    (hr : out + SubstripRAM.room l.side b.height (SlotnetColumnFrame.framedStage (cfg.stage i) frame) ≤ base + total) :
    BlockSpaceFor cfg l w i b out frame := by
  have hL := S.keys i
  have hf := S.output.of_le (show l.temp ≤ base + total by have := S.temp; have := S.records; omega)
  have hm : l.side ≤ 2 ^ (Nat.log2 (l.side + 1) + 1) :=
    (Nat.le_succ _).trans (((Nat.log2_lt (Nat.succ_ne_zero l.side)).mp (Nat.lt_succ_self _)).le)
  have hb : 2 ^ b.height * l.side ≤ 2 ^ GridJobs.bitsFor l.side cfg.width i := by
    calc
      _ ≤ 2 ^ cfg.width i * 2 ^ (Nat.log2 (l.side + 1) + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) hm
      _ = _ := by rw [← pow_add, GridJobs.bitsFor, Nat.add_assoc]
  refine ⟨?_, ?_, S.temp, S.records.trans hout, S.output.of_le hr, ?_, S.columns,
    hb.trans_lt (Nat.pow_lt_pow_right (by decide) hL), hb, ?_, S.tag⟩
  · exact hf.of_le ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right b.fit 1)) _).trans S.masks)
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (b.fit.trans (Nat.le_succ _))) _).trans S.masks
  · exact S.columns.of_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right b.fit 1))
  · exact Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) hL)

/-- Execute the descriptor stream and append each job's moves contiguously.
All route data and headers are preserved, so every job reads the same masks. -/
theorem execFor (cfg : Parameters) {w base desc : ℕ} (l : Layout) (jobs : List (GridJobs.Job l.side)) (x : Data 100)
    (hm : 0 < l.side) (hd : l.active ≤ l.side)
    (hs : SpaceFor cfg w l base desc jobs.length (remainingTimeFor cfg.width 0 jobs))
    (hheight : ∀ job ∈ jobs, ∀ b frame, job.task = .block b frame → b.height ≤ cfg.width job.stage)
    (hc : x.regs cursor = desc) (hn : x.regs limit = desc + jobs.length * registers.length)
    (h₁ : x.regs one = 1) (houtput : x.regs output = base)
    (headers : ∀ k : Fin jobs.length,
      Block.HoldsList (desc + k.val * registers.length) ((fieldsFor cfg l (jobs.get k)).map Prod.snd) x.mem)
    (hdata : ∀ a, l.masks ≤ a → a < l.masks + l.side * l.side → Fits w (x.mem a)) :
    let words := jobs.flatMap (jobWord cfg l x.mem)
    ∃ y, ExecWithin w (GridHeaders.codeFor cfg) x y (remainingTimeFor cfg.width 0 jobs + 2) ∧
      Block.HoldsList base (words.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs output = base + words.length ∧ words.length ≤ remainingTimeFor cfg.width 0 jobs ∧
      ∀ a < l.temp, y.mem a = x.mem a := by
  let T := remainingTimeFor cfg.width 0 jobs
  let word (k : ℕ) := (jobs.take k).flatMap (jobWord cfg l x.mem)
  let P (k : ℕ) (z : Data 100) : Prop :=
    Block.HoldsList base ((word k).map ColumnTurnsRAM.encodeMove) z.mem ∧
    z.regs output = base + (word k).length ∧ (word k).length ≤ prefixTimeFor cfg.width k jobs ∧
    ∀ a < l.temp, z.mem a = x.mem a
  let descs (k : Fin jobs.length) := fieldsFor cfg l (jobs.get k)
  let cost (k : ℕ) := ((jobs[k]?.map fun job => GridJobs.timeFor cfg.width job - 265).getD 0)
  have hcost (k : ℕ) (hk : k < jobs.length) :
      2 * registers.length + 3 + cost k + remainingTimeFor cfg.width (k + 1) jobs ≤ remainingTimeFor cfg.width k jobs := by
    let i : Fin jobs.length := ⟨k, hk⟩
    have hC : cost k = GridJobs.timeFor cfg.width (jobs.get i) - 265 := by
      simp only [cost, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]; rfl
    have hT := next_timeFor (width := cfg.width) jobs i
    have hr := registers_length
    have hbig : 265 ≤ GridJobs.timeFor cfg.width (jobs.get i) := by
      unfold GridJobs.timeFor
      split <;> omega
    change remainingTimeFor cfg.width k jobs = _ + remainingTimeFor cfg.width (k + 1) jobs at hT
    omega
  have hbelow : l.temp ≤ base := by have := hs.records; have := hs.temp; omega
  have hmaskEnd : l.masks + l.side * l.side ≤ l.temp :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans hs.masks
  have hh (i : Fin jobs.length) (a : Data 100) (ha : P i.val a) :
      Block.HoldsList (desc + i.val * registers.length) ((descs i).map Prod.snd) a.mem := by
    apply (headers i).frame
    intro addr _ hlt
    apply ha.2.2.2
    have hl : ((descs i).map Prod.snd).length = registers.length := by
      rw [List.length_map, ← fieldsFor_registers cfg l (jobs.get i), List.length_map]
    change addr < desc + i.val * registers.length + ((descs i).map Prod.snd).length at hlt
    rw [hl, Nat.add_assoc, ← Nat.succ_mul] at hlt
    exact hlt.trans_le ((Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _).trans hs.header)
  have hbody (i : Fin jobs.length) (z a : Data 100) (hz : P i.val z) (ham : a.mem = z.mem)
      (har : ∀ r, r ≠ cursor → r ∉ registers → a.regs r = z.regs r)
      (hv : ∀ p ∈ descs i, a.regs p.1 = p.2) :
      ∃ y, ExecWithin w (GridStep.codeFor cfg) a y (cost i.val) ∧ P (i.val + 1) y ∧
        y.regs cursor = a.regs cursor ∧ y.regs limit = a.regs limit ∧ y.regs one = a.regs one := by
    let job := jobs.get i
    let addr := a.regs output
    obtain ⟨hzw, hzo, hzb, hzf⟩ := hz
    have hao : addr = base + (word i.val).length := (har output (by decide) output_notMem).trans hzo
    have hrm : addr + jobRoom cfg l job ≤ base + T := by
      have hr := jobRoom_le cfg l job hd
      have h₀ := split_timeFor (width := cfg.width) jobs i.val
      have h₂ := next_timeFor (width := cfg.width) jobs i
      change prefixTimeFor cfg.width i.val jobs + remainingTimeFor cfg.width i.val jobs = T at h₀
      change remainingTimeFor cfg.width i.val jobs = GridJobs.timeFor cfg.width job + _ at h₂
      omega
    have hd' (ad : ℕ) (hl : l.masks ≤ ad) (hu : ad < l.masks + l.side * l.side) : Fits w (a.mem ad) := by
      rw [ham, hzf ad (hu.trans_le hmaskEnd)]
      exact hdata ad hl hu
    obtain ⟨y, hy, hyw, hyo, hlen, hcur, hlim, hone, hyf⟩ := exec_jobFor cfg l job a hm hd hv
      (fun b frame he => block_spaceFor cfg l hs job.stage b addr frame (hheight job (List.get_mem ..) b frame he)
        (by omega) (by simpa only [jobRoom, he] using hrm))
      (fun he => hs.output.of_le (by simpa only [jobRoom, he] using hrm))
      (hs.columns.of_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right hd 1))) hs.tag hd'
    have he : jobWord cfg l a.mem job = jobWord cfg l x.mem job :=
      jobWord_congr cfg l job (fun ad _ hu => (congrFun ham ad).trans (hzf ad (hu.trans_le hmaskEnd)))
    have hnxt : jobs.take (i.val + 1) = jobs.take i.val ++ [job] := by
      rw [List.take_add, List.drop_eq_getElem_cons i.isLt, List.take_succ_cons, List.take_zero]
      rfl
    have hW : word (i.val + 1) = word i.val ++ jobWord cfg l x.mem job := by
      simp only [word, hnxt, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hp : prefixTimeFor cfg.width (i.val + 1) jobs = prefixTimeFor cfg.width i.val jobs + GridJobs.timeFor cfg.width job := by
      simp only [prefixTimeFor, hnxt, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    have hCf : cost i.val = GridJobs.timeFor cfg.width job - 265 := by
      simp only [cost, List.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some]; rfl
    refine ⟨y, hCf.symm ▸ hy, ⟨?_, ?_, ?_, ?_⟩, hcur, hlim, hone⟩
    · rw [hW, List.map_append]
      have hzw' : Block.HoldsList base ((word i.val).map ColumnTurnsRAM.encodeMove) y.mem := by
        apply hzw.frame
        intro ad h₀ h₂
        rw [List.length_map] at h₂
        exact (hyf ad (.inr (hs.records.trans h₀)) (.inl (by omega))).trans (congrFun ham ad)
      have hyw' : Block.HoldsList (base + ((word i.val).map ColumnTurnsRAM.encodeMove).length)
          ((jobWord cfg l x.mem job).map ColumnTurnsRAM.encodeMove) y.mem := by
        rw [List.length_map, ← hao, ← he]
        exact hyw
      exact hzw'.append hyw'
    · rw [hW, List.length_append, ← he]
      simpa only [Nat.add_assoc] using hyo.trans (congrArg (· + (jobWord cfg l a.mem job).length) hao)
    · rw [hW, List.length_append, hp, ← he]
      exact Nat.add_le_add hzb (hlen.trans (jobRoom_le cfg l job hd))
    · intro a' ha'
      exact (hyf a' (.inl ha') (.inl (by omega))).trans ((congrFun ham a').trans (hzf _ ha'))
  have hstart : P 0 x := by
    simp only [P, word, prefixTimeFor, List.take_zero, List.flatMap_nil, List.map_nil, List.length_nil,
      List.sum_nil, Nat.add_zero, houtput, Block.holdsList_nil, le_refl, implies_true, and_self]
  obtain ⟨y, hy, hyw, hyo, hylen, hyf⟩ := RAMRegisterHeader.exec_stream (w := w) cursor limit one registers
    (GridStep.codeFor cfg) descs P cost (fun k => remainingTimeFor cfg.width k jobs) x (by decide) registers_nodup registers_pos
    (fun i => fieldsFor_registers cfg l (jobs.get i)) registers_safe
    (hs.output.of_le (hs.header.trans (hbelow.trans (Nat.le_add_right ..)))) hcost hh
    (fun i z a hz hm _ _ _ hr hv => hbody i z a hz hm hr hv)
    (by decide) limit_notMem hstart hc hn h₁
  refine ⟨y, hy, ?_, ?_, ?_, hyf⟩
  · simpa only [word, List.take_length] using hyw
  · simpa only [word, List.take_length] using hyo
  · simpa only [word, prefixTimeFor, remainingTimeFor, List.take_length, List.drop_zero] using hylen

theorem room_le (l : Layout) (job : GridJobs.Job l.side) (hd : l.active ≤ l.side) :
    room l job ≤ GridJobs.time l.unit job :=
  jobRoom_le (standardParameters l.unit) l job hd

theorem wordFor_congr (l : Layout) (job : GridJobs.Job l.side) {mem memory : ℕ → ℕ}
    (hf : ∀ addr, l.masks ≤ addr → addr < l.masks + l.side * l.side → memory addr = mem addr) :
    wordFor l memory job = wordFor l mem job :=
  jobWord_congr (standardParameters l.unit) l job hf

theorem exec_job {w : ℕ} (l : Layout) (job : GridJobs.Job l.side) (x : Data 100)
    (hm : 0 < l.side) (hd : l.active ≤ l.side)
    (hvalues : ∀ p ∈ fields l job, x.regs p.1 = p.2)
    (hblock : ∀ b j, job.task = .block b j → BlockSpace l w job.stage b (x.regs output) j)
    (hpad : job.task = .pad → Fits w (x.regs output + l.active))
    (hcol : Fits w (18 * (l.active + 1))) (htag : Fits w 245)
    (hdata : ∀ a, l.masks ≤ a → a < l.masks + l.side * l.side → Fits w (x.mem a)) :
    let word := wordFor l x.mem job
    let out := x.regs output
    ∃ y, ExecWithin w GridStep.code x y (GridJobs.time l.unit job - 265) ∧
      Block.HoldsList out (word.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs output = out + word.length ∧ word.length ≤ room l job ∧
      y.regs cursor = x.regs cursor ∧ y.regs limit = x.regs limit ∧ y.regs one = x.regs one ∧
      Frame l out word.length x.mem y.mem := by
  let cfg := standardParameters l.unit
  apply exec_jobFor cfg l job x hm hd hvalues _ hpad hcol htag hdata
  intro b j ht
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := hblock b j ht
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩

theorem exec {w base desc : ℕ} (l : Layout) (jobs : List (GridJobs.Job l.side)) (x : Data 100)
    (hm : 0 < l.side) (hd : l.active ≤ l.side)
    (hs : Space w l base desc jobs.length (remainingTime l.unit 0 jobs))
    (hheight : ∀ job ∈ jobs, ∀ b frame, job.task = .block b frame → b.height ≤ substripWidth job.stage l.unit)
    (hc : x.regs cursor = desc) (hn : x.regs limit = desc + jobs.length * registers.length)
    (h₁ : x.regs one = 1) (houtput : x.regs output = base)
    (headers : ∀ k : Fin jobs.length,
      Block.HoldsList (desc + k.val * registers.length) ((fields l (jobs.get k)).map Prod.snd) x.mem)
    (hdata : ∀ a, l.masks ≤ a → a < l.masks + l.side * l.side → Fits w (x.mem a)) :
    let words := jobs.flatMap (wordFor l x.mem)
    ∃ y, ExecWithin w GridHeaders.code x y (remainingTime l.unit 0 jobs + 2) ∧
      Block.HoldsList base (words.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs output = base + words.length ∧ words.length ≤ remainingTime l.unit 0 jobs ∧
      ∀ a < l.temp, y.mem a = x.mem a := by
  let cfg := standardParameters l.unit
  obtain ⟨h₁', h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hs
  exact execFor cfg l jobs x hm hd ⟨h₁', h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    hheight hc hn h₁ houtput headers hdata

end Rubik.Cube.Slotnet61.GridEmitter
