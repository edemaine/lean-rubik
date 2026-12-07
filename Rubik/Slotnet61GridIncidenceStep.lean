module

public import Rubik.Slotnet61GridIncidenceRead
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all Rubik.ColumnTrialRecordRAM
import Mathlib.Tactic

/-! Skip padding, empty blocks, and dense stages while scanning grid jobs. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridIncidenceScan

open Cslib.WordRAM GeometryEnumeration GridIncidenceFields

def emitBlock : Code .standard 24 :=
  (Code.seq IncidenceVisit.setup IncidenceVisit.code).rename bank

def skip : Code .standard 24 := ram[dest ← dest]

def sparseIndex (s : ℕ) : Prop := s < 5 ∨ (31 ≤ s ∧ s < 34) ∨ s = 24 ∨ s = 47 ∨ s = 54

instance (s : ℕ) : Decidable (sparseIndex s) := by unfold sparseIndex; infer_instance

def classify : Code .standard 24 :=
  .seq (ram[tmp ← #24]) (.branch (.eq stage tmp) (ram[tmp ← one])
    (.seq (ram[tmp ← #47]) (.branch (.eq stage tmp) (ram[tmp ← one])
      (.seq (ram[tmp ← #54]) (.branch (.eq stage tmp) (ram[tmp ← one])
        (.seq (ram[tmp ← #5]) (.branch (.lt stage tmp) (ram[tmp ← one])
          (.branch (.lt stage thirtyone) (ram[tmp ← zero])
            (.seq (ram[tmp ← #34]) (.branch (.lt stage tmp) (ram[tmp ← one]) (ram[tmp ← zero])))))))))))

def emit : Code .standard 24 := .seq classify
  (.branch (.eq height zero) skip (.branch (.eq tmp zero) skip emitBlock))

def words {m : ℕ} (d W : ℕ) (j : Fin m) (job : GridJobs.Job m) : List ℕ :=
  ((selectorBlock job).toList).flatMap (IncidenceVisit.words d W j)

def columns {m : ℕ} (d W : ℕ) (j : Fin m) (job : GridJobs.Job m) : ℕ :=
  (((selectorBlock job).toList).flatMap (Block.columnsAt d W j)).length

def Kept (i : Fin 24) : Prop := i = active ∨ i = depth ∨ i = width ∨ (16 ≤ i.val ∧ i ≠ tmp)

structure Result (x y : Data 24) (ws : List ℕ) : Prop where
  destVal : y.regs dest = x.regs dest + ws.length
  data : Block.HoldsList (x.regs dest) ws y.mem
  memory : ∀ a, a < x.regs dest ∨ x.regs dest + ws.length ≤ a → y.mem a = x.mem a
  regs : ∀ i, Kept i → y.regs i = x.regs i

private theorem skip_exec {w : ℕ} (x : Data 24) :
    ExecWithin w skip x x 1 := by
  have h : x.set dest (x.regs dest) = x := by cases x; simp [Data.set]
  simpa only [skip, h] using (ExecWithin.copy (w := w) (B := .standard) (x := x) (d := dest) (s := dest))

private theorem skipped (x : Data 24) : Result x x [] :=
  ⟨(Nat.add_zero _).symm, Block.holdsList_nil (x.regs dest) x.mem, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem emitBlock_exec {w m d W : ℕ} (x : Data 24) (j : Fin m) (b : Block m)
    (h : IncidenceVisit.Inputs (x.comap bank) d W j b) (hd : d ≤ m) (hw : 0 < W)
    (hfit : Fits w (m + W)) (hk : b.strip ≤ m / W)
    (hf : Fits w (x.regs dest + (IncidenceVisit.words d W j b).length)) :
    ∃ y, ExecWithin w emitBlock x y (30 + 15 * (b.columnsAt d W j).length) ∧
      Result x y (IncidenceVisit.words d W j b) := by
  let p := x.comap bank
  have hm : Fits w m := hfit.of_le (Nat.le_add_right ..)
  have hcap : Fits w ((b.strip + 1) * W) := hfit.of_le (by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right ((Nat.mul_le_mul_right W hk).trans (Nat.div_mul_le_self ..)) _)
  obtain ⟨t, ht, hregs, hdest, hmem, hW⟩ := IncidenceVisit.setup_exec p j b h hd hm hcap
  obtain ⟨z, hz, hzd, hzm, hzf, hzr⟩ := IncidenceVisit.exec t j b hd hw hregs hm (by
    rw [hdest]; exact hf)
  rw [hdest, hmem] at hzf
  rw [hdest] at hzd hzm
  obtain ⟨y, hy, ⟨hyout, hym, hyf, hyr⟩, hframe⟩ := ExecWithin.rename_post (Fin.castAdd_injective 16 8)
    (Q := fun z => z.regs IncidenceVisit.dest = p.regs IncidenceVisit.dest +
        (IncidenceVisit.words d W j b).length ∧
      Block.HoldsList (p.regs IncidenceVisit.dest) (IncidenceVisit.words d W j b) z.mem ∧
      (∀ a, a < p.regs IncidenceVisit.dest ∨ p.regs IncidenceVisit.dest +
        (IncidenceVisit.words d W j b).length ≤ a → z.mem a = p.mem a) ∧
      (z.regs IncidenceVisit.active = p.regs IncidenceVisit.active ∧
        z.regs IncidenceVisit.depth = p.regs IncidenceVisit.depth ∧ z.regs IncidenceVisit.width = p.regs IncidenceVisit.width))
    ⟨z, ht.seq hz, hzd, hzm, hzf, (hzr _ (by decide) (by decide)).trans (hregs.activeCount.trans h.activeCount.symm),
      (hzr _ (by decide) (by decide)).trans (hregs.depthVal.trans h.depthVal.symm),
      (hzr _ (by decide) (by decide)).trans (hW.trans h.stripWidth.symm)⟩
  refine ⟨y, hy.mono (by omega), ⟨hyout, hym, hyf, ?_⟩⟩
  intro i hi
  rcases hi with rfl | rfl | rfl | hi
  · exact hyr.1
  · exact hyr.2.1
  · exact hyr.2.2
  · exact hframe i (fun k he => by
      have hk' := k.isLt
      have he' := congrArg Fin.val he
      change k.val = i.val at he'
      have := hi.1
      omega)

set_option maxHeartbeats 1200000 in
private theorem classify_exec {w s : ℕ} (x : Data 24) (hs : x.regs stage = s)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (ht : x.regs thirtyone = 31)
    (hf : Fits w 34) :
    ExecWithin w classify x (x.set tmp (if sparseIndex s then 1 else 0)) 18 := by
  have h54 : Fits w 54 := by
    change 54 < 2 ^ w
    change 34 < 2 ^ w at hf
    have hw : 6 ≤ w := by
      by_contra! h
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 5 by omega)
      omega
    exact (by decide : 54 < 2 ^ 6).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have h24 := hf.of_le (by decide : 24 ≤ 34)
  have h47 := h54.of_le (by decide : 47 ≤ 54)
  have h5 := hf.of_le (by decide : 5 ≤ 34)
  by_cases ha : s = 24
  · have h : sparseIndex s := by unfold sparseIndex; omega
    ram_eval [classify, hs, ho, hf, h24, ha, h, Data.set_set]
  by_cases hb : s = 47
  · have h : sparseIndex s := by unfold sparseIndex; omega
    ram_eval [classify, hs, ho, hf, h24, h47, ha, hb, h, Data.set_set]
  by_cases hc : s = 54
  · have h : sparseIndex s := by unfold sparseIndex; omega
    ram_eval [classify, hs, ho, hf, h24, h47, h54, ha, hb, hc, h, Data.set_set]
  by_cases h₁ : s < 5
  · have h : sparseIndex s := by unfold sparseIndex; omega
    ram_eval [classify, hs, ho, hz, ht, h5, hf, h24, h47, h54, ha, hb, hc, h₁, h, Data.set_set]
  by_cases h₂ : s < 31
  · have h : ¬sparseIndex s := by unfold sparseIndex; omega
    ram_eval [classify, hs, ho, hz, ht, h5, hf, h24, h47, h54, ha, hb, hc, h₁, h₂, h, Data.set_set]
  by_cases h₃ : s < 34
  · have h : sparseIndex s := by unfold sparseIndex; omega
    ram_eval [classify, hs, ho, hz, ht, h5, hf, h24, h47, h54, ha, hb, hc, h₁, h₂, h₃, h, Data.set_set]
  · have h : ¬sparseIndex s := by unfold sparseIndex; omega
    ram_eval [classify, hs, ho, hz, ht, h5, hf, h24, h47, h54, ha, hb, hc, h₁, h₂, h₃, h, Data.set_set]

private theorem kept_not_tmp {i : Fin 24} (h : Kept i) : i ≠ tmp := by
  rcases h with rfl | rfl | rfl | h <;> first | decide | exact h.2

private theorem result_before_classify {x y : Data 24} {v : ℕ} {ws : List ℕ}
    (h : Result (x.set tmp v) y ws) : Result x y ws := by
  have hd : (x.set tmp v).regs dest = x.regs dest := Data.set_regs_of_ne (by decide) _
  refine ⟨by simpa only [hd] using h.destVal, by simpa only [hd] using h.data,
    fun a ha => h.memory a (by simpa only [hd] using ha), fun i hi => ?_⟩
  exact (h.regs i hi).trans (Data.set_regs_of_ne (kept_not_tmp hi) _)

private theorem dispatch {w T s h : ℕ} (x : Data 24) (ws : List ℕ)
    (hs : x.regs stage = s) (hh : x.regs height = h)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (ht : x.regs thirtyone = 31)
    (hf : Fits w 34)
    (hn : (h = 0 ∨ ¬sparseIndex s) → ws = [])
    (hy : 0 < h → sparseIndex s →
      ∃ y, ExecWithin w emitBlock (x.set tmp 1) y T ∧ Result (x.set tmp 1) y ws) :
    ∃ y, ExecWithin w emit x y (T + 23) ∧ Result x y ws := by
  let a := x.set tmp (if sparseIndex s then 1 else 0)
  have ha := classify_exec x hs hz ho ht hf
  have h₀ : (Cond.eq height zero).Holds a ↔ h = 0 := by
    simp only [Cond.holds_eq, a, Data.set_regs_of_ne (by decide : height ≠ tmp),
      Data.set_regs_of_ne (by decide : zero ≠ tmp), hh, hz]
  by_cases he : h = 0
  · rw [hn (.inl he)]
    exact ⟨a, (ha.seq (ExecWithin.branch_pos (h₀.mpr he) (skip_exec a))).mono (by omega),
      result_before_classify (skipped a)⟩
  have h₁ : (Cond.eq tmp zero).Holds a ↔ ¬sparseIndex s := by
    simp only [Cond.holds_eq, a, Data.set_regs_self, Data.set_regs_of_ne (by decide : zero ≠ tmp), hz]
    by_cases h : sparseIndex s <;> simp [h]
  by_cases h' : sparseIndex s
  · obtain ⟨y, hy', hP⟩ := hy (by omega) h'
    rw [← show a = x.set tmp 1 by simp only [a, ite_eq_left h']] at hy' hP
    exact ⟨y, (ha.seq (ExecWithin.branch_neg (mt h₀.mp he)
      (ExecWithin.branch_neg (fun h => h₁.mp h h') hy'))).mono (by omega),
      result_before_classify hP⟩
  · rw [hn (.inr h')]
    exact ⟨a, (ha.seq (ExecWithin.branch_neg (mt h₀.mp he)
      (ExecWithin.branch_pos (h₁.mpr h') (skip_exec a)))).mono (by omega),
      result_before_classify (skipped a)⟩

/-- Expand a loaded grid header using its own row and strip fields. -/
theorem emit_exec {w p : ℕ} (l : GridStep.Layout) (j : Fin l.side) (job : GridJobs.Job l.side)
    (x : Data 24) (hd : l.active ≤ l.side) (hW : 0 < l.superWidth)
    (hk : job.strip ≤ l.side / l.superWidth) (hfit : Fits w (l.side + l.superWidth))
    (hdata : Block.HoldsList p ((GridHeaders.fields l job).map Prod.snd) x.mem)
    (ha : x.regs active = l.active) (hj : x.regs depth = j.val) (hw : x.regs width = l.superWidth)
    (ho : x.regs one = 1) (hz : x.regs zero = 0) (ht : x.regs thirtyone = 31)
    (hh : x.regs height = x.mem (p + heightOffset))
    (hs : x.regs stage = x.mem (p + stageOffset))
    (hconst : Fits w 34)
    (hfirst : x.regs first = x.mem (p + firstOffset))
    (hstrip : x.regs strip = x.mem (p + stripOffset))
    (hf : Fits w (x.regs dest + (words l.active l.superWidth j job).length)) :
    ∃ y, ExecWithin w emit x y (53 + 15 * columns l.active l.superWidth j job) ∧
      Result x y (words l.active l.superWidth j job) := by
  rcases job with ⟨k, i, task⟩
  cases task with
  | pad =>
    have hv := hh.trans (pad_height hdata)
    exact dispatch (T := 30) x [] rfl hv hz ho ht hconst
      (fun _ => rfl) (fun h _ => (Nat.not_lt_zero _ h).elim)
  | block b frame =>
    obtain ⟨hv, hsv, hfv, hkv⟩ := block_words hdata
    let blk : Block l.side := ⟨k, i, b⟩
    let job : GridJobs.Job l.side := ⟨k, i, .block b frame⟩
    let d := l.active
    let W := l.superWidth
    have isSparse : i ∈ sparseStages ↔ sparseIndex i.val := by
      fin_cases i <;> decide
    have hsel (hp : i ∈ sparseStages ∧ 0 < b.height) : selectorBlock job = some blk :=
      ite_eq_left hp
    have he (hp : i ∈ sparseStages ∧ 0 < b.height) :
        words d W j job = IncidenceVisit.words d W j blk ∧
          columns d W j job = (blk.columnsAt d W j).length := by
      simp only [words, columns, hsel hp, Option.toList_some, List.flatMap_singleton, and_self]
    obtain ⟨y, hy, hr⟩ := dispatch (T := 30 + 15 * columns d W j job) x
      (words d W j job) (hs.trans hsv) (hh.trans hv) hz ho ht hconst (by
        intro h
        have hn : ¬ (i ∈ sparseStages ∧ 0 < b.height) := by
          rw [isSparse]
          unfold sparseIndex at h ⊢
          omega
        have hn' : selectorBlock job = none := ite_eq_right hn
        simp only [words, hn', Option.toList_none, List.flatMap_nil]) (by
        intro h h'
        have hp := he ⟨isSparse.mpr h', h⟩
        rw [hp.1] at hf ⊢
        rw [hp.2]
        apply emitBlock_exec (x.set tmp 1) j blk
        · exact ⟨(Data.set_regs_of_ne (by decide : one ≠ tmp) 1).trans ho,
            (Data.set_regs_of_ne (by decide : stage ≠ tmp) 1).trans (hs.trans hsv),
            (Data.set_regs_of_ne (by decide : first ≠ tmp) 1).trans (hfirst.trans hfv),
            (Data.set_regs_of_ne (by decide : height ≠ tmp) 1).trans (hh.trans hv),
            (Data.set_regs_of_ne (by decide : depth ≠ tmp) 1).trans hj,
            (Data.set_regs_of_ne (by decide : active ≠ tmp) 1).trans ha,
            (Data.set_regs_of_ne (by decide : strip ≠ tmp) 1).trans (hstrip.trans hkv),
            (Data.set_regs_of_ne (by decide : width ≠ tmp) 1).trans hw⟩
        · exact hd
        · exact hW
        · exact hfit
        · exact hk
        · simpa only [Data.set_regs_of_ne (by decide : dest ≠ tmp)] using hf)
    refine ⟨y, ?_, hr⟩
    change ExecWithin w emit x y (53 + 15 * columns d W j job)
    exact hy.mono (by omega)

def classifyFor (mask : ℕ) : Code .standard 24 := ram[
  tmp ← #mask;
  tmp ← tmp >>> stage;
  tmp ← tmp &&& one ]

def emitFor (mask : ℕ) : Code .standard 24 := .seq (classifyFor mask)
  (.branch (.eq height zero) skip (.branch (.eq tmp zero) skip emitBlock))

def wordsFor {m : ℕ} (stages : List (Fin 61)) (d W : ℕ) (j : Fin m) (job : GridJobs.Job m) : List ℕ :=
  ((selectorBlockFor stages job).toList).flatMap (IncidenceVisit.words d W j)

def columnsFor {m : ℕ} (stages : List (Fin 61)) (d W : ℕ) (j : Fin m) (job : GridJobs.Job m) : ℕ :=
  (((selectorBlockFor stages job).toList).flatMap (Block.columnsAt d W j)).length

private theorem classify_execFor {w s mask : ℕ} (x : Data 24)
    (hs : x.regs stage = s) (ho : x.regs one = 1) (hmask : Fits w mask) :
    ExecWithin w (classifyFor mask) x (x.set tmp (if mask.testBit s = true then 1 else 0)) 18 := by
  let v := mask >>> s
  have hv : Fits w v := hmask.of_le (Nat.shiftRight_le ..)
  have hbit : v &&& 1 = if mask.testBit s = true then 1 else 0 := by
    rw [Nat.and_one_is_mod, ColumnTrialRecordRAM.bit_digit]
    cases h : mask.testBit s <;> simp [h]
  have he : ExecWithin w (classifyFor mask) x (((x.set tmp mask).set tmp v).set tmp (v &&& 1)) 3 := by
    unfold classifyFor
    ram_eval [hs, ho, hmask, v, hv]
  simpa only [hbit, Data.set_set] using he.mono (by decide : 3 ≤ 18)

private theorem dispatchFor {select : ℕ}{w T s h : ℕ} (x : Data 24) (ws : List ℕ)
    (hs : x.regs stage = s) (hh : x.regs height = h)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hmask : Fits w select)
    (hn : (h = 0 ∨ select.testBit s = false) → ws = [])
    (hy : 0 < h → select.testBit s = true →
      ∃ y, ExecWithin w emitBlock (x.set tmp 1) y T ∧ Result (x.set tmp 1) y ws) :
    ∃ y, ExecWithin w (emitFor select) x y (T + 23) ∧ Result x y ws := by
  let a := x.set tmp (if select.testBit s = true then 1 else 0)
  have ha := classify_execFor x hs ho hmask
  have h₀ : (Cond.eq height zero).Holds a ↔ h = 0 := by
    simp only [Cond.holds_eq, a, Data.set_regs_of_ne (by decide : height ≠ tmp),
      Data.set_regs_of_ne (by decide : zero ≠ tmp), hh, hz]
  by_cases he : h = 0
  · rw [hn (.inl he)]
    exact ⟨a, (ha.seq (ExecWithin.branch_pos (h₀.mpr he) (skip_exec a))).mono (by omega),
      result_before_classify (skipped a)⟩
  have h₁ : (Cond.eq tmp zero).Holds a ↔ select.testBit s = false := by
    simp only [Cond.holds_eq, a, Data.set_regs_self, Data.set_regs_of_ne (by decide : zero ≠ tmp), hz]
    by_cases h : select.testBit s = true <;> simp [h]
  by_cases h' : select.testBit s = true
  · obtain ⟨y, hy', hP⟩ := hy (by omega) h'
    rw [← show a = x.set tmp 1 by simp only [a, ite_eq_left h']] at hy' hP
    exact ⟨y, (ha.seq (ExecWithin.branch_neg (mt h₀.mp he)
      (ExecWithin.branch_neg (fun h => Bool.noConfusion (h'.symm.trans (h₁.mp h))) hy'))).mono (by omega),
      result_before_classify hP⟩
  · rw [hn (.inr (Bool.eq_false_iff.mpr h'))]
    exact ⟨a, (ha.seq (ExecWithin.branch_neg (mt h₀.mp he)
      (ExecWithin.branch_pos (h₁.mpr (Bool.eq_false_iff.mpr h')) (skip_exec a)))).mono (by omega),
      result_before_classify (skipped a)⟩

/-- Expand a loaded grid header using its own row and strip fields. -/
theorem emit_execFor {w p select : ℕ} (cfg : GridStep.Parameters) (stages : List (Fin 61))
    (hselect : ∀ i : Fin 61, i ∈ stages ↔ select.testBit i.val = true) (l : GridStep.Layout) (j : Fin l.side) (job : GridJobs.Job l.side)
    (x : Data 24) (hd : l.active ≤ l.side) (hW : 0 < l.superWidth)
    (hk : job.strip ≤ l.side / l.superWidth) (hfit : Fits w (l.side + l.superWidth))
    (hdata : Block.HoldsList p ((GridHeaders.fieldsFor cfg l job).map Prod.snd) x.mem)
    (ha : x.regs active = l.active) (hj : x.regs depth = j.val) (hw : x.regs width = l.superWidth)
    (ho : x.regs one = 1) (hz : x.regs zero = 0) (hmask : Fits w select)
    (hh : x.regs height = x.mem (p + heightOffset))
    (hs : x.regs stage = x.mem (p + stageOffset))
    (hconst : Fits w 34)
    (hfirst : x.regs first = x.mem (p + firstOffset))
    (hstrip : x.regs strip = x.mem (p + stripOffset))
    (hf : Fits w (x.regs dest + (wordsFor stages l.active l.superWidth j job).length)) :
    ∃ y, ExecWithin w (emitFor select) x y (53 + 15 * columnsFor stages l.active l.superWidth j job) ∧
      Result x y (wordsFor stages l.active l.superWidth j job) := by
  rcases job with ⟨k, i, task⟩
  cases task with
  | pad =>
    have hv := hh.trans (pad_heightFor cfg hdata)
    exact dispatchFor (T := 30) x [] rfl hv hz ho hmask
      (fun _ => rfl) (fun h _ => (Nat.not_lt_zero _ h).elim)
  | block b frame =>
    obtain ⟨hv, hsv, hfv, hkv⟩ := block_wordsFor cfg hdata
    let blk : Block l.side := ⟨k, i, b⟩
    let job : GridJobs.Job l.side := ⟨k, i, .block b frame⟩
    let d := l.active
    let W := l.superWidth
    have hsel (hp : i ∈ stages ∧ 0 < b.height) : selectorBlockFor stages job = some blk :=
      ite_eq_left hp
    have he (hp : i ∈ stages ∧ 0 < b.height) :
        wordsFor stages d W j job = IncidenceVisit.words d W j blk ∧
          columnsFor stages d W j job = (blk.columnsAt d W j).length := by
      simp only [wordsFor, columnsFor, hsel hp, Option.toList_some, List.flatMap_singleton, and_self]
    obtain ⟨y, hy, hr⟩ := dispatchFor (T := 30 + 15 * columnsFor stages d W j job) x
      (wordsFor stages d W j job) (hs.trans hsv) (hh.trans hv) hz ho hmask (by
        intro h
        have hn : ¬ (i ∈ stages ∧ 0 < b.height) := by
          rintro ⟨hi, hp⟩
          rcases h with he | he
          · omega
          · exact Bool.noConfusion ((hselect i).mp hi |>.symm.trans he)
        have hn' : selectorBlockFor stages job = none := ite_eq_right hn
        simp only [wordsFor, hn', Option.toList_none, List.flatMap_nil]) (by
        intro h h'
        have hp := he ⟨(hselect i).mpr h', h⟩
        rw [hp.1] at hf ⊢
        rw [hp.2]
        apply emitBlock_exec (x.set tmp 1) j blk
        · exact ⟨(Data.set_regs_of_ne (by decide : one ≠ tmp) 1).trans ho,
            (Data.set_regs_of_ne (by decide : stage ≠ tmp) 1).trans (hs.trans hsv),
            (Data.set_regs_of_ne (by decide : first ≠ tmp) 1).trans (hfirst.trans hfv),
            (Data.set_regs_of_ne (by decide : height ≠ tmp) 1).trans (hh.trans hv),
            (Data.set_regs_of_ne (by decide : depth ≠ tmp) 1).trans hj,
            (Data.set_regs_of_ne (by decide : active ≠ tmp) 1).trans ha,
            (Data.set_regs_of_ne (by decide : strip ≠ tmp) 1).trans (hstrip.trans hkv),
            (Data.set_regs_of_ne (by decide : width ≠ tmp) 1).trans hw⟩
        · exact hd
        · exact hW
        · exact hfit
        · exact hk
        · simpa only [Data.set_regs_of_ne (by decide : dest ≠ tmp)] using hf)
    refine ⟨y, ?_, hr⟩
    change ExecWithin w (emitFor select) x y (53 + 15 * columnsFor stages d W j job)
    exact hy.mono (by omega)

end Rubik.Cube.Slotnet61.GridIncidenceScan
