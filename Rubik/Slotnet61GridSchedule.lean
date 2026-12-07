module

public import Rubik.Slotnet61GridStageHeaders
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Expand compact shapes into the complete grid schedule. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridSchedule

open Cslib.WordRAM

def stripAt (j : ℕ) : ℕ := j / 61
def stageAt (j : ℕ) : Fin 61 := ⟨j % 61, Nat.mod_lt _ (by decide)⟩

theorem rows_at (m d u W j : ℕ) :
    GridShape.rows m d u W j =
      let k := stripAt j
      let i := stageAt j
      let n := stripHeight d W k / substripWidth i u + 1
      [k, i.val, stripStart d W k, stripHeight d W k, substripWidth i u, n, OneTurnStage.padding n] := by
  have h : stripAt j * 61 + (stageAt j).val = j := by change j / 61 * 61 + j % 61 = j; omega
  simpa only [h] using GridShape.rows_at m d u W (stripAt j) (stageAt j)

private theorem rangeStages (n : ℕ) :
    (List.range (61 * n)).map (fun j => (stripAt j, stageAt j)) =
      (List.range n).flatMap (fun k => (List.finRange 61).map (k, ·)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [Nat.mul_succ, List.range_add, List.map_append, ih]
    congr 1
    simp only [List.map_map, Function.comp_def]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_finRange]
    · intro j h₁ h₂
      have hj : j < 61 := by simpa only [List.length_map, List.length_range] using h₁
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      apply Prod.ext
      · unfold stripAt
        omega
      · apply Fin.ext
        unfold stageAt
        change (61 * n + j) % 61 = j
        omega

def shapeJobs (l : GridStep.Layout) (hd : l.active ≤ l.side) (j : ℕ) : List (GridJobs.Job l.side) :=
  GridJobs.stageJobs hd l.unit l.superWidth (stripAt j) (stageAt j)

theorem shapeJobs_eq (l : GridStep.Layout) (hd : l.active ≤ l.side) :
    (List.range (GridShape.size l.side l.superWidth)).flatMap (shapeJobs l hd) =
      GridJobs.jobs hd l.unit l.superWidth := by
  let f (p : ℕ × Fin 61) := GridJobs.stageJobs hd l.unit l.superWidth p.1 p.2
  have h : ((List.range (GridShape.size l.side l.superWidth)).map (fun j => (stripAt j, stageAt j))).flatMap f =
      (List.range (GridShape.size l.side l.superWidth)).flatMap (shapeJobs l hd) := List.flatMap_map ..
  rw [← h, GridShape.size, Nat.mul_comm _ 61, rangeStages]
  simp only [GridJobs.jobs, List.flatMap_assoc, List.flatMap_map, f]

def bank (r : Fin 35) : Fin 42 := Fin.castAdd 7 r
abbrev cursor : Fin 42 := 35
abbrev stop : Fin 42 := 36
abbrev padCount : Fin 42 := 37
abbrev logBits : Fin 42 := 38
abbrev padTags : Fin 42 := 39
abbrev tagAddress : Fin 42 := 40
abbrev one := bank GridStageHeaders.one
abbrev dest := bank GridStageHeaders.dest
abbrev stageIndex := bank GridStageHeaders.index
abbrev stageLimit := bank GridStageHeaders.limit
abbrev stageBlocks := bank GridStageHeaders.blockCount
abbrev stageWidth := bank GridStageHeaders.width
abbrev stageNumber := bank (GridStageHeaders.bank GridHeaderWriter.stage)
abbrev stageBits := bank (GridStageHeaders.bank GridHeaderWriter.bits)
abbrev stagePad := bank (GridStageHeaders.bank GridHeaderWriter.padTurn)

def registers : List (Fin 42) :=
  [bank (GridStageHeaders.bank GridHeaderWriter.strip), bank (GridStageHeaders.bank GridHeaderWriter.stage),
    bank GridStageHeaders.lo, bank GridStageHeaders.size, bank GridStageHeaders.width,
    bank GridStageHeaders.blockCount, padCount]

def startStage : Code .standard 42 := ram[
  stageIndex ← #0;
  stageLimit ← stageBlocks + padCount;
  stageBits ← stageWidth + logBits;
  tagAddress ← padTags + stageNumber;
  stagePad ← *tagAddress ]

def step : Code .standard 42 := .seq startStage (GridStageHeaders.code.rename bank)
def code : Code .standard 42 := RAMRegisterHeader.stream cursor stop one registers step

def fields (l : GridStep.Layout) (j : ℕ) : List (Fin 42 × ℕ) :=
  registers.zip (GridShape.rows l.side l.active l.unit l.superWidth j)

theorem fields_fst (l : GridStep.Layout) (j : ℕ) : (fields l j).map Prod.fst = registers := rfl
theorem fields_snd (l : GridStep.Layout) (j : ℕ) :
    (fields l j).map Prod.snd = GridShape.rows l.side l.active l.unit l.superWidth j := rfl

private theorem shape_length_le (l : GridStep.Layout) (hd : l.active ≤ l.side) (j : ℕ) :
    (shapeJobs l hd j).length ≤ l.side + 4 := by
  rw [shapeJobs, GridStageHeaders.stage_length]
  have hh : stripHeight l.active l.superWidth (stripAt j) ≤ l.side :=
    (Nat.sub_le ..).trans ((min_le_left ..).trans hd)
  have hn := Nat.div_le_self (stripHeight l.active l.superWidth (stripAt j)) (substripWidth (stageAt j) l.unit)
  have hp := OneTurnStage.padding_lt
    (stripHeight l.active l.superWidth (stripAt j) / substripWidth (stageAt j) l.unit + 1)
  dsimp only
  omega

def budget (m : ℕ) := (2 * GridHeaders.registers.length + 21) * (m + 4) + 24

theorem budget_le (m W : ℕ) :
    budget m * GridShape.size m W + 2 ≤ 60000 * (m + 1) ^ 2 := by
  have hreg := GridHeaders.registers_length
  have hs : GridShape.size m W ≤ 61 * (m + 1) := by
    have h := Nat.div_le_self m W
    unfold GridShape.size
    omega
  have hb : budget m ≤ 908 * (m + 1) := by
    unfold budget
    have h := Nat.mul_le_mul_right (m + 4) (show 2 * GridHeaders.registers.length + 21 ≤ 221 by omega)
    omega
  have h₁ := Nat.mul_le_mul hb hs
  have h₂ : (908 * (m + 1)) * (61 * (m + 1)) = 55388 * (m + 1) ^ 2 := by ring
  have h₃ : 1 ≤ (m + 1) ^ 2 := pow_pos (Nat.succ_pos _) _
  omega

structure Constants (x : Data 42) (l : GridStep.Layout) (tags : ℕ) : Prop where
  c0 : x.regs (bank (GridStageHeaders.bank GridHeaderWriter.zero)) = 0
  c1 : x.regs one = 1
  c4 : x.regs (bank (GridStageHeaders.bank GridHeaderWriter.four)) = 4
  c18 : x.regs (bank (GridStageHeaders.bank GridHeaderWriter.eighteen)) = 18
  side : x.regs (bank (GridStageHeaders.bank GridHeaderWriter.side)) = l.side
  active : x.regs (bank (GridStageHeaders.bank GridHeaderWriter.active)) = l.active
  width : x.regs (bank (GridStageHeaders.bank GridHeaderWriter.superWidth)) = l.superWidth
  masks : x.regs (bank (GridStageHeaders.bank GridHeaderWriter.masks)) = l.masks
  temp : x.regs (bank (GridStageHeaders.bank GridHeaderWriter.temp)) = l.temp
  records : x.regs (bank (GridStageHeaders.bank GridHeaderWriter.records)) = l.records
  log : x.regs logBits = (l.side + 1).log2 + 1
  tagBase : x.regs padTags = tags

private theorem Constants.frame {x y : Data 42} {l : GridStep.Layout} {tags : ℕ}
    (h : Constants x l tags)
    (hf : ∀ r : Fin 42, (1 ≤ r.val ∧ r.val ≤ 10) ∨ r = padTags ∨ r = logBits → y.regs r = x.regs r) :
    Constants y l tags :=
  ⟨(hf _ (by decide)).trans h.c0, (hf _ (by decide)).trans h.c1, (hf _ (by decide)).trans h.c4,
    (hf _ (by decide)).trans h.c18, (hf _ (by decide)).trans h.side, (hf _ (by decide)).trans h.active,
    (hf _ (by decide)).trans h.width, (hf _ (by decide)).trans h.masks, (hf _ (by decide)).trans h.temp,
    (hf _ (by decide)).trans h.records, (hf _ (by decide)).trans h.log, (hf _ (by decide)).trans h.tagBase⟩

private theorem outside_bank (j : Fin 42) (hj : 35 ≤ j.val) : ∀ i, bank i ≠ j := by
  intro i h
  have hh := congrArg Fin.val h
  change i.val = j.val at hh
  have := i.isLt
  omega

private theorem start_exec {w tags : ℕ} (l : GridStep.Layout) (hd : l.active ≤ l.side) (j : ℕ)
    (x : Data 42) (hc : Constants x l tags)
    (hl : ∀ p ∈ fields l j, x.regs p.1 = p.2)
    (ht : x.mem (tags + (stageAt j).val) = GridStep.padTag (stageAt j))
    (htFit : Fits w (tags + 61)) (hbFit : Fits w (GridJobs.bits l.side l.unit (stageAt j)))
    (hnFit : Fits w (shapeJobs l hd j).length) :
    ∃ y, ExecWithin w startStage x y 5 ∧ Constants y l tags ∧
      GridStageHeaders.Registers (y.comap bank) l (stripAt j) (stageAt j) ∧
      (y.comap bank).regs GridStageHeaders.index = 0 ∧ y.mem = x.mem ∧
      y.regs cursor = x.regs cursor ∧ y.regs stop = x.regs stop ∧ y.regs dest = x.regs dest := by
  let k := stripAt j
  let i := stageAt j
  let s := stripStart l.active l.superWidth k
  let h := stripHeight l.active l.superWidth k
  let b := substripWidth i l.unit
  let n := h / b + 1
  let p := OneTurnStage.padding n
  let bits := GridJobs.bits l.side l.unit i
  have he : fields l j = registers.zip [k, i.val, s, h, b, n, p] := by
    unfold fields
    rw [rows_at]
  rw [he] at hl
  have hk := hl (bank (GridStageHeaders.bank GridHeaderWriter.strip), k) (by simp [registers])
  have hi := hl (bank (GridStageHeaders.bank GridHeaderWriter.stage), i.val) (by simp [registers])
  have hs := hl (bank GridStageHeaders.lo, s) (by simp [registers])
  have hh := hl (bank GridStageHeaders.size, h) (by simp [registers])
  have hbw := hl (bank GridStageHeaders.width, b) (by simp [registers])
  have hn := hl (bank GridStageHeaders.blockCount, n) (by simp [registers])
  have hp := hl (padCount, p) (by simp [registers])
  have hb : b + ((l.side + 1).log2 + 1) = bits := by simp only [b, bits, GridJobs.bits, Nat.add_assoc]
  have ha := htFit.of_le (Nat.add_le_add_left i.isLt.le tags)
  have hnFit' : Fits w (n + p) := by
    simpa only [shapeJobs, GridStageHeaders.stage_length, h, b, n, p, i, k] using hnFit
  let y := (x.set (bank GridStageHeaders.index) 0).set (bank GridStageHeaders.limit) (n + p)
    |>.set (bank (GridStageHeaders.bank GridHeaderWriter.bits)) bits
    |>.set tagAddress (tags + i.val)
    |>.set (bank (GridStageHeaders.bank GridHeaderWriter.padTurn)) (GridStep.padTag i)
  have hy : ExecWithin w startStage x y 5 := by
    have hBits : Fits w bits := hbFit
    unfold startStage
    ram_eval [y, n, p, i, b, hn, hp, hi, hbw, ha, hBits, hnFit', hb, ht, hc.tagBase, hc.log, fits_zero]
  have hc' : Constants y l tags := hc.frame (fun r hr => by
    have hne (v : Fin 42) (hv : v.val = 24 ∨ v.val = 25 ∨ v.val = 16 ∨ v.val = 40 ∨ v.val = 17) :
        r ≠ v := fun he => by
      have hz := congrArg Fin.val he
      rcases hr with hh | hh | hh
      · omega
      · rw [hh] at hz; change 39 = v.val at hz; omega
      · rw [hh] at hz; change 38 = v.val at hz; omega
    simp only [y, Data.set_regs_of_ne (hne (bank GridStageHeaders.index) (by decide)),
      Data.set_regs_of_ne (hne (bank GridStageHeaders.limit) (by decide)),
      Data.set_regs_of_ne (hne (bank (GridStageHeaders.bank GridHeaderWriter.bits)) (by decide)),
      Data.set_regs_of_ne (hne (bank (GridStageHeaders.bank GridHeaderWriter.padTurn)) (by decide)),
      Data.set_regs_of_ne (hne tagAddress (by decide))]
    )
  have hreg : GridStageHeaders.Registers (y.comap bank) l k i := by
    have common : GridHeaderWriter.Common ((y.comap bank).comap GridStageHeaders.bank) l k :=
      ⟨hc'.c0, hc'.c1, hc'.side, hc'.active, hc'.width, by simpa +decide [y, Data.comap] using hk⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, common, hc'.c4, hc'.c18, hc'.masks, hc'.temp, hc'.records, ?_, ?_, ?_⟩
    · simpa +decide [y, Data.comap] using hn
    · simp +decide [y, Data.comap, hn, p]
    · simpa +decide [y, Data.comap] using hs
    · simpa +decide [y, Data.comap] using hh
    · simpa +decide [y, Data.comap] using hbw
    · simpa +decide [y, Data.comap] using hi
    · simp +decide [y, Data.comap, bits]
    · simp +decide [y, Data.comap, i]
  exact ⟨y, hy, hc', hreg, by simp +decide [y, Data.comap], rfl,
    by simp +decide [y], by simp +decide [y], by simp +decide [y]⟩

/-- Read the small shape records and build the complete grid descriptor
stream. The only other memory read is the fixed table of padding turn tags. -/
theorem exec {w base out tags : ℕ} (l : GridStep.Layout) (hd : l.active ≤ l.side)
    (x : Data 42) (hc : Constants x l tags)
    (hx : x.regs cursor = base) (ho : x.regs dest = out)
    (hs : x.regs stop = base + GridShape.size l.side l.superWidth * registers.length)
    (hshape : ∀ j < GridShape.size l.side l.superWidth,
      Block.HoldsList (base + j * registers.length) (GridShape.rows l.side l.active l.unit l.superWidth j) x.mem)
    (htag : ∀ i : Fin 61, x.mem (tags + i.val) = GridStep.padTag i)
    (hbase : base + GridShape.size l.side l.superWidth * registers.length ≤ out)
    (htags : tags + 61 ≤ out)
    (hfit : Fits w (out + (GridJobs.jobs hd l.unit l.superWidth).length * GridHeaders.registers.length))
    (hspace : ∀ i, GridStageHeaders.Space w l i)
    (hbits : ∀ i, Fits w (GridJobs.bits l.side l.unit i)) :
    let jobs := GridJobs.jobs hd l.unit l.superWidth
    let words := jobs.flatMap fun job => (GridHeaders.fields l job).map Prod.snd
    ∃ y, ExecWithin w code x y (60000 * (l.side + 1) ^ 2) ∧
      y.regs dest = out + jobs.length * GridHeaders.registers.length ∧ Block.HoldsList out words y.mem ∧
      ∀ a, a < out ∨ out + words.length ≤ a → y.mem a = x.mem a := by
  intro jobs words
  let n := GridShape.size l.side l.superWidth
  let s := GridHeaders.registers.length
  let f (j : GridJobs.Job l.side) := (GridHeaders.fields l j).map Prod.snd
  have hlen (j : GridJobs.Job l.side) : (f j).length = s := by
    simp only [f, s, List.length_map, ← GridHeaders.fields_registers l j]
  let pre (j : ℕ) := ((List.range j).flatMap (shapeJobs l hd)).flatMap f
  have hpref (j : ℕ) : pre (j + 1) = pre j ++ (shapeJobs l hd j).flatMap f := by
    simp only [pre, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have hall : pre n = words := by unfold pre; rw [shapeJobs_eq]
  have hlenall : words.length = jobs.length * s := RAMDescriptorWriter.records_length _ f hlen
  have hle (j : ℕ) (hj : j ≤ n) : (pre j).length ≤ words.length := by
    have hp : (List.range j).IsPrefix (List.range n) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
      rw [hk, List.range_add]
      exact List.prefix_append ..
    rw [← hall]
    exact ((hp.flatMap _).flatMap _).length_le
  let P (j : ℕ) (y : Data 42) := Constants y l tags ∧ y.regs dest = out + (pre j).length ∧
    Block.HoldsList out (pre j) y.mem ∧ ∀ a, a < out ∨ out + (pre j).length ≤ a → y.mem a = x.mem a
  let rem (j : ℕ) := budget l.side * (n - j)
  let localCost := (2 * s + 21) * (l.side + 4) + 7
  have hcost (j : ℕ) (hj : j < n) : 2 * registers.length + 3 + localCost + rem (j + 1) ≤ rem j := by
    have he : n - j = n - (j + 1) + 1 := by omega
    change 17 + localCost + budget l.side * (n - (j + 1)) ≤ budget l.side * (n - j)
    rw [he, Nat.mul_add, Nat.mul_one]
    change 17 + ((2 * s + 21) * (l.side + 4) + 7) + budget l.side * (n - (j + 1)) ≤
      budget l.side * (n - (j + 1)) + ((2 * s + 21) * (l.side + 4) + 24)
    omega
  have hmem (i : Fin n) (y : Data 42) (hy : P i.val y) :
      Block.HoldsList (base + i.val * registers.length) ((fields l i.val).map Prod.snd) y.mem := by
    rw [fields_snd]
    apply (hshape i.val i.isLt).frame
    intro a _ ha
    exact hy.2.2.2 a (.inl (ha.trans_le (by
      change base + i.val * 7 + 7 ≤ out
      change base + n * 7 ≤ out at hbase
      have hi := i.isLt
      omega)))
  have hbody (i : Fin n) (y a : Data 42) (hy : P i.val y) (ham : a.mem = y.mem)
      (hac : a.regs cursor = base + (i.val + 1) * registers.length)
      (has : a.regs stop = base + n * registers.length) (ha1 : a.regs one = 1)
      (haf : ∀ j, j ≠ cursor → j ∉ registers → a.regs j = y.regs j)
      (hafields : ∀ p ∈ fields l i.val, a.regs p.1 = p.2) :
      ∃ z, ExecWithin w step a z localCost ∧ P (i.val + 1) z ∧
        z.regs cursor = a.regs cursor ∧ z.regs stop = a.regs stop ∧ z.regs one = a.regs one := by
    let j := i.val
    let k := stripAt j
    let stage := stageAt j
    let p := out + (pre j).length
    let js := shapeJobs l hd j
    have hconst : Constants a l tags := hy.1.frame (fun r hr => by
      apply haf
      · intro he
        subst r
        exact (by decide : ¬((1 ≤ cursor.val ∧ cursor.val ≤ 10) ∨ cursor = padTags ∨ cursor = logBits)) hr
      · simp only [registers, List.mem_cons, List.not_mem_nil, or_false]
        intro hm
        have hv : r.val = 11 ∨ r.val = 12 ∨ r.val = 27 ∨ r.val = 28 ∨ r.val = 29 ∨ r.val = 26 ∨ r.val = 37 := by
          rcases hm with h | h | h | h | h | h | h <;>
            subst r <;> decide
        rcases hr with h | h | h
        · omega
        · subst r; norm_num [padTags] at hv
        · subst r; norm_num [logBits] at hv)
    have hread : a.mem (tags + stage.val) = GridStep.padTag stage := by
      rw [ham, hy.2.2.2 _ (.inl ((Nat.add_lt_add_left stage.isLt tags).trans_le htags))]
      exact htag stage
    have hpad := hfit.of_le (htags.trans (Nat.le_add_right ..))
    have hplen : (pre (j + 1)).length = (pre j).length + js.length * s := by
      rw [hpref, List.length_append]
      exact congrArg ((pre j).length + ·) (RAMDescriptorWriter.records_length js f hlen)
    have hprefix := hle (j + 1) i.isLt
    rw [hplen, hlenall] at hprefix
    have hnext : Fits w (p + js.length * s) := hfit.of_le (by
      change out + (pre j).length + js.length * s ≤ out + jobs.length * s
      omega)
    have hnFit : Fits w js.length := hnext.of_le
      ((Nat.le_mul_of_pos_right _ GridHeaders.registers_pos).trans (Nat.le_add_left ..))
    obtain ⟨b, hb, hbconst, hbreg, hbi, hbm, hbc, hbs, hbd⟩ :=
      start_exec l hd j a hconst hafields hread hpad (hbits stage) hnFit
    have hdp : (b.comap bank).regs GridStageHeaders.dest = p :=
      hbd.trans ((haf dest (by decide) (by decide)).trans hy.2.1)
    obtain ⟨z, hz, ⟨hzd, hzw, hzf, hzr⟩, hzreg⟩ := ExecWithin.rename_post (Fin.castAdd_injective 35 7)
      (GridStageHeaders.exec l hd k stage (b.comap bank) hbreg hbi hdp (hspace stage) hnext)
    have hzc := hzreg cursor (outside_bank _ (by decide))
    have hzs := hzreg stop (outside_bank _ (by decide))
    have hzone : z.regs one = 1 := hzr.common.const1
    have hzconst : Constants z l tags :=
      ⟨hzr.common.const0, hzone, hzr.const4, hzr.const18, hzr.common.limit, hzr.common.limitActive,
        hzr.common.width, hzr.maskBase, hzr.tempBase, hzr.recordBase,
        (hzreg logBits (outside_bank _ (by decide))).trans hbconst.log,
        (hzreg padTags (outside_bank _ (by decide))).trans hbconst.tagBase⟩
    have hbefore : Block.HoldsList out (pre j) z.mem := hy.2.2.1.frame (fun c _ h => by
      exact (hzf c (.inl h)).trans ((congrFun hbm c).trans (congrFun ham c)))
    refine ⟨z, (hb.seq hz).mono ?_, ⟨hzconst, ?_, ?_, ?_⟩, hzc.trans hbc, hzs.trans hbs, hzone.trans ha1.symm⟩
    · have hmul : (2 * s + 21) * js.length ≤ (2 * s + 21) * (l.side + 4) :=
        Nat.mul_le_mul_left _ (shape_length_le l hd j)
      change 5 + ((2 * s + 21) * js.length + 2) ≤ localCost
      unfold localCost
      omega
    · change z.regs dest = out + (pre (j + 1)).length
      rw [hplen]
      exact hzd.trans (Nat.add_assoc ..)
    · change Block.HoldsList out (pre (j + 1)) z.mem
      rw [hpref]
      exact hbefore.append hzw
    · intro addr haddr
      have haddr' : addr < p ∨ p + js.length * s ≤ addr := by
        change addr < out ∨ out + (pre (j + 1)).length ≤ addr at haddr
        rw [hplen] at haddr
        dsimp [p]
        omega
      exact (hzf addr haddr').trans ((congrFun hbm addr).trans ((congrFun ham addr).trans
        (hy.2.2.2 addr (by
          change addr < out ∨ out + (pre j).length ≤ addr
          change addr < out ∨ out + (pre (j + 1)).length ≤ addr at haddr
          rw [hplen] at haddr
          omega))))
  have hP : P 0 x := ⟨hc, by simpa only [pre, List.range_zero, List.flatMap_nil, List.length_nil, Nat.add_zero]
    using ho, Block.holdsList_nil out x.mem, fun _ _ => rfl⟩
  obtain ⟨y, hy, hfinish⟩ := RAMRegisterHeader.exec_stream cursor stop one registers step
    (fun j : Fin n => fields l j.val) P (fun _ => localCost) rem x
    (by decide) (by decide) (by decide) (fun j => fields_fst l j.val) (by decide)
    (hfit.of_le (hbase.trans (Nat.le_add_right ..))) hcost hmem hbody
    (by decide) (by decide) hP hx hs hc.c1
  refine ⟨y, hy.mono ?_, ?_, ?_, ?_⟩
  · simpa only [rem, Nat.sub_zero, n] using budget_le l.side l.superWidth
  · simpa only [hall, hlenall, s] using hfinish.2.1
  · simpa only [hall] using hfinish.2.2.1
  · simpa only [hall] using hfinish.2.2.2

/-- The normalized seven-word geometry descriptor for a configured stage. -/
def shapeWords (cfg : GridStep.Parameters) (l : GridStep.Layout) (j : ℕ) : List ℕ :=
  let k := stripAt j
  let i := stageAt j
  let h := stripHeight l.active l.superWidth k
  let n := h / cfg.width i + 1
  [k, i.val, stripStart l.active l.superWidth k, h, cfg.width i, n, OneTurnStage.padding n]

theorem shapeWords_length (cfg : GridStep.Parameters) (l : GridStep.Layout) (j : ℕ) :
    (shapeWords cfg l j).length = 7 := rfl

theorem shapeWords_eq (cfg : GridStep.Parameters) (l : GridStep.Layout)
    (table : List (ℕ × ℕ))
    (hw : ∀ i : Fin 61, GridShape.widthFactorOf i.val table * l.unit = cfg.width i) (j : ℕ) :
    GridShape.rowsFor table l.side l.active l.unit l.superWidth j = shapeWords cfg l j := by
  have h : stripAt j * 61 + (stageAt j).val = j := by change j / 61 * 61 + j % 61 = j; omega
  simpa only [h, hw, shapeWords] using
    GridShape.rows_atFor table l.side l.active l.unit l.superWidth (stripAt j) (stageAt j)

def shapeJobsFor (cfg : GridStep.Parameters) (l : GridStep.Layout) (hd : l.active ≤ l.side) (j : ℕ) : List (GridJobs.Job l.side) :=
  GridJobs.stageJobsFor hd cfg.width l.superWidth (stripAt j) (stageAt j)

theorem shapeJobs_eqFor (cfg : GridStep.Parameters) (l : GridStep.Layout) (hd : l.active ≤ l.side) :
    (List.range (GridShape.size l.side l.superWidth)).flatMap (shapeJobsFor cfg l hd) =
      GridJobs.jobsFor hd cfg.width l.superWidth := by
  let f (p : ℕ × Fin 61) := GridJobs.stageJobsFor hd cfg.width l.superWidth p.1 p.2
  have h : ((List.range (GridShape.size l.side l.superWidth)).map (fun j => (stripAt j, stageAt j))).flatMap f =
      (List.range (GridShape.size l.side l.superWidth)).flatMap (shapeJobsFor cfg l hd) := List.flatMap_map ..
  rw [← h, GridShape.size, Nat.mul_comm _ 61, rangeStages]
  simp only [GridJobs.jobsFor, List.flatMap_assoc, List.flatMap_map, f]

def fieldsFor (cfg : GridStep.Parameters) (l : GridStep.Layout) (j : ℕ) : List (Fin 42 × ℕ) :=
  registers.zip (shapeWords cfg l j)

theorem fields_fstFor (cfg : GridStep.Parameters) (l : GridStep.Layout) (j : ℕ) : (fieldsFor cfg l j).map Prod.fst = registers := rfl
theorem fields_sndFor (cfg : GridStep.Parameters) (l : GridStep.Layout) (j : ℕ) :
    (fieldsFor cfg l j).map Prod.snd = shapeWords cfg l j := rfl

private theorem shape_length_leFor (cfg : GridStep.Parameters) (l : GridStep.Layout) (hd : l.active ≤ l.side) (j : ℕ) :
    (shapeJobsFor cfg l hd j).length ≤ l.side + 4 := by
  rw [shapeJobsFor, GridStageHeaders.stage_lengthFor]
  have hh : stripHeight l.active l.superWidth (stripAt j) ≤ l.side :=
    (Nat.sub_le ..).trans ((min_le_left ..).trans hd)
  have hn := Nat.div_le_self (stripHeight l.active l.superWidth (stripAt j)) (cfg.width (stageAt j))
  have hp := OneTurnStage.padding_lt
    (stripHeight l.active l.superWidth (stripAt j) / cfg.width (stageAt j) + 1)
  dsimp only
  omega

private theorem start_execFor (cfg : GridStep.Parameters) {w tags : ℕ} (l : GridStep.Layout) (hd : l.active ≤ l.side) (j : ℕ)
    (x : Data 42) (hc : Constants x l tags)
    (hl : ∀ p ∈ fieldsFor cfg l j, x.regs p.1 = p.2)
    (ht : x.mem (tags + (stageAt j).val) = GridStep.padTagFor cfg (stageAt j))
    (htFit : Fits w (tags + 61)) (hbFit : Fits w (GridJobs.bitsFor l.side cfg.width (stageAt j)))
    (hnFit : Fits w (shapeJobsFor cfg l hd j).length) :
    ∃ y, ExecWithin w startStage x y 5 ∧ Constants y l tags ∧
      GridStageHeaders.RegistersFor cfg (y.comap bank) l (stripAt j) (stageAt j) ∧
      (y.comap bank).regs GridStageHeaders.index = 0 ∧ y.mem = x.mem ∧
      y.regs cursor = x.regs cursor ∧ y.regs stop = x.regs stop ∧ y.regs dest = x.regs dest := by
  let k := stripAt j
  let i := stageAt j
  let s := stripStart l.active l.superWidth k
  let h := stripHeight l.active l.superWidth k
  let b := cfg.width i
  let n := h / b + 1
  let p := OneTurnStage.padding n
  let bits := GridJobs.bitsFor l.side cfg.width i
  have he : fieldsFor cfg l j = registers.zip [k, i.val, s, h, b, n, p] := by
    rfl
  rw [he] at hl
  have hk := hl (bank (GridStageHeaders.bank GridHeaderWriter.strip), k) (by simp [registers])
  have hi := hl (bank (GridStageHeaders.bank GridHeaderWriter.stage), i.val) (by simp [registers])
  have hs := hl (bank GridStageHeaders.lo, s) (by simp [registers])
  have hh := hl (bank GridStageHeaders.size, h) (by simp [registers])
  have hbw := hl (bank GridStageHeaders.width, b) (by simp [registers])
  have hn := hl (bank GridStageHeaders.blockCount, n) (by simp [registers])
  have hp := hl (padCount, p) (by simp [registers])
  have hb : b + ((l.side + 1).log2 + 1) = bits := by simp only [b, bits, GridJobs.bitsFor, Nat.add_assoc]
  have ha := htFit.of_le (Nat.add_le_add_left i.isLt.le tags)
  have hnFit' : Fits w (n + p) := by
    simpa only [shapeJobsFor, GridStageHeaders.stage_lengthFor, h, b, n, p, i, k] using hnFit
  let y := (x.set (bank GridStageHeaders.index) 0).set (bank GridStageHeaders.limit) (n + p)
    |>.set (bank (GridStageHeaders.bank GridHeaderWriter.bits)) bits
    |>.set tagAddress (tags + i.val)
    |>.set (bank (GridStageHeaders.bank GridHeaderWriter.padTurn)) (GridStep.padTagFor cfg i)
  have hy : ExecWithin w startStage x y 5 := by
    have hBits : Fits w bits := hbFit
    unfold startStage
    ram_eval [y, n, p, i, b, hn, hp, hi, hbw, ha, hBits, hnFit', hb, ht, hc.tagBase, hc.log, fits_zero]
  have hc' : Constants y l tags := hc.frame (fun r hr => by
    have hne (v : Fin 42) (hv : v.val = 24 ∨ v.val = 25 ∨ v.val = 16 ∨ v.val = 40 ∨ v.val = 17) :
        r ≠ v := fun he => by
      have hz := congrArg Fin.val he
      rcases hr with hh | hh | hh
      · omega
      · rw [hh] at hz; change 39 = v.val at hz; omega
      · rw [hh] at hz; change 38 = v.val at hz; omega
    simp only [y, Data.set_regs_of_ne (hne (bank GridStageHeaders.index) (by decide)),
      Data.set_regs_of_ne (hne (bank GridStageHeaders.limit) (by decide)),
      Data.set_regs_of_ne (hne (bank (GridStageHeaders.bank GridHeaderWriter.bits)) (by decide)),
      Data.set_regs_of_ne (hne (bank (GridStageHeaders.bank GridHeaderWriter.padTurn)) (by decide)),
      Data.set_regs_of_ne (hne tagAddress (by decide))]
    )
  have hreg : GridStageHeaders.RegistersFor cfg (y.comap bank) l k i := by
    have common : GridHeaderWriter.Common ((y.comap bank).comap GridStageHeaders.bank) l k :=
      ⟨hc'.c0, hc'.c1, hc'.side, hc'.active, hc'.width, by simpa +decide [y, Data.comap] using hk⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, common, hc'.c4, hc'.c18, hc'.masks, hc'.temp, hc'.records, ?_, ?_, ?_⟩
    · simpa +decide [y, Data.comap] using hn
    · simp +decide [y, Data.comap, hn, p]
    · simpa +decide [y, Data.comap] using hs
    · simpa +decide [y, Data.comap] using hh
    · simpa +decide [y, Data.comap] using hbw
    · simpa +decide [y, Data.comap] using hi
    · simp +decide [y, Data.comap, bits]
    · simp +decide [y, Data.comap, i]
  exact ⟨y, hy, hc', hreg, by simp +decide [y, Data.comap], rfl,
    by simp +decide [y], by simp +decide [y], by simp +decide [y]⟩

/-- Read the small shape records and build the complete grid descriptor
stream. The only other memory read is the fixed table of padding turn tags. -/
theorem execFor (cfg : GridStep.Parameters) {w base out tags : ℕ} (l : GridStep.Layout) (hd : l.active ≤ l.side)
    (x : Data 42) (hc : Constants x l tags)
    (hx : x.regs cursor = base) (ho : x.regs dest = out)
    (hs : x.regs stop = base + GridShape.size l.side l.superWidth * registers.length)
    (hshape : ∀ j < GridShape.size l.side l.superWidth,
      Block.HoldsList (base + j * registers.length) (shapeWords cfg l j) x.mem)
    (htag : ∀ i : Fin 61, x.mem (tags + i.val) = GridStep.padTagFor cfg i)
    (hbase : base + GridShape.size l.side l.superWidth * registers.length ≤ out)
    (htags : tags + 61 ≤ out)
    (hfit : Fits w (out + (GridJobs.jobsFor hd cfg.width l.superWidth).length * GridHeaders.registers.length))
    (hspace : ∀ i, GridStageHeaders.SpaceFor cfg w l i)
    (hbits : ∀ i, Fits w (GridJobs.bitsFor l.side cfg.width i)) :
    let jobs := GridJobs.jobsFor hd cfg.width l.superWidth
    let words := jobs.flatMap fun job => (GridHeaders.fieldsFor cfg l job).map Prod.snd
    ∃ y, ExecWithin w code x y (60000 * (l.side + 1) ^ 2) ∧
      y.regs dest = out + jobs.length * GridHeaders.registers.length ∧ Block.HoldsList out words y.mem ∧
      ∀ a, a < out ∨ out + words.length ≤ a → y.mem a = x.mem a := by
  intro jobs words
  let n := GridShape.size l.side l.superWidth
  let s := GridHeaders.registers.length
  let f (j : GridJobs.Job l.side) := (GridHeaders.fieldsFor cfg l j).map Prod.snd
  have hlen (j : GridJobs.Job l.side) : (f j).length = s := by
    simp only [f, s, List.length_map, ← GridHeaders.fieldsFor_registers cfg l j]
  let pre (j : ℕ) := ((List.range j).flatMap (shapeJobsFor cfg l hd)).flatMap f
  have hpref (j : ℕ) : pre (j + 1) = pre j ++ (shapeJobsFor cfg l hd j).flatMap f := by
    simp only [pre, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have hall : pre n = words := by unfold pre; rw [shapeJobs_eqFor]
  have hlenall : words.length = jobs.length * s := RAMDescriptorWriter.records_length _ f hlen
  have hle (j : ℕ) (hj : j ≤ n) : (pre j).length ≤ words.length := by
    have hp : (List.range j).IsPrefix (List.range n) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
      rw [hk, List.range_add]
      exact List.prefix_append ..
    rw [← hall]
    exact ((hp.flatMap _).flatMap _).length_le
  let P (j : ℕ) (y : Data 42) := Constants y l tags ∧ y.regs dest = out + (pre j).length ∧
    Block.HoldsList out (pre j) y.mem ∧ ∀ a, a < out ∨ out + (pre j).length ≤ a → y.mem a = x.mem a
  let rem (j : ℕ) := budget l.side * (n - j)
  let localCost := (2 * s + 21) * (l.side + 4) + 7
  have hcost (j : ℕ) (hj : j < n) : 2 * registers.length + 3 + localCost + rem (j + 1) ≤ rem j := by
    have he : n - j = n - (j + 1) + 1 := by omega
    change 17 + localCost + budget l.side * (n - (j + 1)) ≤ budget l.side * (n - j)
    rw [he, Nat.mul_add, Nat.mul_one]
    change 17 + ((2 * s + 21) * (l.side + 4) + 7) + budget l.side * (n - (j + 1)) ≤
      budget l.side * (n - (j + 1)) + ((2 * s + 21) * (l.side + 4) + 24)
    omega
  have hmem (i : Fin n) (y : Data 42) (hy : P i.val y) :
      Block.HoldsList (base + i.val * registers.length) ((fieldsFor cfg l i.val).map Prod.snd) y.mem := by
    rw [fields_sndFor]
    apply (hshape i.val i.isLt).frame
    intro a _ ha
    exact hy.2.2.2 a (.inl (ha.trans_le (by
      change base + i.val * 7 + 7 ≤ out
      change base + n * 7 ≤ out at hbase
      have hi := i.isLt
      omega)))
  have hbody (i : Fin n) (y a : Data 42) (hy : P i.val y) (ham : a.mem = y.mem)
      (hac : a.regs cursor = base + (i.val + 1) * registers.length)
      (has : a.regs stop = base + n * registers.length) (ha1 : a.regs one = 1)
      (haf : ∀ j, j ≠ cursor → j ∉ registers → a.regs j = y.regs j)
      (hafields : ∀ p ∈ fieldsFor cfg l i.val, a.regs p.1 = p.2) :
      ∃ z, ExecWithin w step a z localCost ∧ P (i.val + 1) z ∧
        z.regs cursor = a.regs cursor ∧ z.regs stop = a.regs stop ∧ z.regs one = a.regs one := by
    let j := i.val
    let k := stripAt j
    let stage := stageAt j
    let p := out + (pre j).length
    let js := shapeJobsFor cfg l hd j
    have hconst : Constants a l tags := hy.1.frame (fun r hr => by
      apply haf
      · intro he
        subst r
        exact (by decide : ¬((1 ≤ cursor.val ∧ cursor.val ≤ 10) ∨ cursor = padTags ∨ cursor = logBits)) hr
      · simp only [registers, List.mem_cons, List.not_mem_nil, or_false]
        intro hm
        have hv : r.val = 11 ∨ r.val = 12 ∨ r.val = 27 ∨ r.val = 28 ∨ r.val = 29 ∨ r.val = 26 ∨ r.val = 37 := by
          rcases hm with h | h | h | h | h | h | h <;>
            subst r <;> decide
        rcases hr with h | h | h
        · omega
        · subst r; norm_num [padTags] at hv
        · subst r; norm_num [logBits] at hv)
    have hread : a.mem (tags + stage.val) = GridStep.padTagFor cfg stage := by
      rw [ham, hy.2.2.2 _ (.inl ((Nat.add_lt_add_left stage.isLt tags).trans_le htags))]
      exact htag stage
    have hpad := hfit.of_le (htags.trans (Nat.le_add_right ..))
    have hplen : (pre (j + 1)).length = (pre j).length + js.length * s := by
      rw [hpref, List.length_append]
      exact congrArg ((pre j).length + ·) (RAMDescriptorWriter.records_length js f hlen)
    have hprefix := hle (j + 1) i.isLt
    rw [hplen, hlenall] at hprefix
    have hnext : Fits w (p + js.length * s) := hfit.of_le (by
      change out + (pre j).length + js.length * s ≤ out + jobs.length * s
      omega)
    have hnFit : Fits w js.length := hnext.of_le
      ((Nat.le_mul_of_pos_right _ GridHeaders.registers_pos).trans (Nat.le_add_left ..))
    obtain ⟨b, hb, hbconst, hbreg, hbi, hbm, hbc, hbs, hbd⟩ :=
      start_execFor cfg l hd j a hconst hafields hread hpad (hbits stage) hnFit
    have hdp : (b.comap bank).regs GridStageHeaders.dest = p :=
      hbd.trans ((haf dest (by decide) (by decide)).trans hy.2.1)
    obtain ⟨z, hz, ⟨hzd, hzw, hzf, hzr⟩, hzreg⟩ := ExecWithin.rename_post (Fin.castAdd_injective 35 7)
      (GridStageHeaders.execFor cfg l hd k stage (b.comap bank) hbreg hbi hdp (hspace stage) hnext)
    have hzc := hzreg cursor (outside_bank _ (by decide))
    have hzs := hzreg stop (outside_bank _ (by decide))
    have hzone : z.regs one = 1 := hzr.common.const1
    have hzconst : Constants z l tags :=
      ⟨hzr.common.const0, hzone, hzr.const4, hzr.const18, hzr.common.limit, hzr.common.limitActive,
        hzr.common.width, hzr.maskBase, hzr.tempBase, hzr.recordBase,
        (hzreg logBits (outside_bank _ (by decide))).trans hbconst.log,
        (hzreg padTags (outside_bank _ (by decide))).trans hbconst.tagBase⟩
    have hbefore : Block.HoldsList out (pre j) z.mem := hy.2.2.1.frame (fun c _ h => by
      exact (hzf c (.inl h)).trans ((congrFun hbm c).trans (congrFun ham c)))
    refine ⟨z, (hb.seq hz).mono ?_, ⟨hzconst, ?_, ?_, ?_⟩, hzc.trans hbc, hzs.trans hbs, hzone.trans ha1.symm⟩
    · have hmul : (2 * s + 21) * js.length ≤ (2 * s + 21) * (l.side + 4) :=
        Nat.mul_le_mul_left _ (shape_length_leFor cfg l hd j)
      change 5 + ((2 * s + 21) * js.length + 2) ≤ localCost
      unfold localCost
      omega
    · change z.regs dest = out + (pre (j + 1)).length
      rw [hplen]
      exact hzd.trans (Nat.add_assoc ..)
    · change Block.HoldsList out (pre (j + 1)) z.mem
      rw [hpref]
      exact hbefore.append hzw
    · intro addr haddr
      have haddr' : addr < p ∨ p + js.length * s ≤ addr := by
        change addr < out ∨ out + (pre (j + 1)).length ≤ addr at haddr
        rw [hplen] at haddr
        dsimp [p]
        omega
      exact (hzf addr haddr').trans ((congrFun hbm addr).trans ((congrFun ham addr).trans
        (hy.2.2.2 addr (by
          change addr < out ∨ out + (pre j).length ≤ addr
          change addr < out ∨ out + (pre (j + 1)).length ≤ addr at haddr
          rw [hplen] at haddr
          omega))))
  have hP : P 0 x := ⟨hc, by simpa only [pre, List.range_zero, List.flatMap_nil, List.length_nil, Nat.add_zero]
    using ho, Block.holdsList_nil out x.mem, fun _ _ => rfl⟩
  obtain ⟨y, hy, hfinish⟩ := RAMRegisterHeader.exec_stream cursor stop one registers step
    (fun j : Fin n => fieldsFor cfg l j.val) P (fun _ => localCost) rem x
    (by decide) (by decide) (by decide) (fun j => fields_fstFor cfg l j.val) (by decide)
    (hfit.of_le (hbase.trans (Nat.le_add_right ..))) hcost hmem hbody
    (by decide) (by decide) hP hx hs hc.c1
  refine ⟨y, hy.mono ?_, ?_, ?_, ?_⟩
  · simpa only [rem, Nat.sub_zero, n] using budget_le l.side l.superWidth
  · simpa only [hall, hlenall, s] using hfinish.2.1
  · simpa only [hall] using hfinish.2.2.1
  · simpa only [hall] using hfinish.2.2.2

end Rubik.Cube.Slotnet61.GridSchedule
