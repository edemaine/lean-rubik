module

public import Rubik.Slotnet61GeometryEnumeration
public import Rubik.RAMDescriptorWriter
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Compute the compact shape of each strip and stage before allocating the
grid emission stream. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridShape

open Cslib.WordRAM

def widthTable : List (ℕ × ℕ) :=
  sparseStageList.map fun i => (i.val, substripWidth i 1)

def widthFactorOf (i : ℕ) (table : List (ℕ × ℕ)) : ℕ :=
  table.foldr (fun (key, value) rest => if i = key then value else rest) 176

def stageWidthFactor (stage : ℕ) : ℕ := widthFactorOf stage widthTable

theorem stageWidthFactor_eq (i : Fin 61) (u : ℕ) :
    stageWidthFactor i.val * u = substripWidth i u := by
  fin_cases i <;> rfl

def rows (_m d u W k : ℕ) : List ℕ :=
  let strip := k / 61
  let stage := k % 61
  let start := stripStart d W strip
  let h := stripHeight d W strip
  let width := stageWidthFactor stage * u
  let count := h / width + 1
  [strip, stage, start, h, width, count, OneTurnStage.padding count]

theorem rows_length (m d u W k : ℕ) : (rows m d u W k).length = 7 := rfl

theorem rows_at (m d u W k : ℕ) (i : Fin 61) :
    rows m d u W (k * 61 + i.val) =
      let count := stripHeight d W k / substripWidth i u + 1
      [k, i.val, stripStart d W k, stripHeight d W k, substripWidth i u, count,
        OneTurnStage.padding count] := by
  have hd : (k * 61 + i.val) / 61 = k := by have := i.isLt; omega
  have hm : (k * 61 + i.val) % 61 = i.val := by omega
  simp only [rows, hd, hm, stageWidthFactor_eq]

theorem grid_count {m d : ℕ} (hd : d ≤ m) (u W : ℕ) :
    (GridJobs.jobs hd u W).length =
      ((List.range (m / W + 1)).map fun k => ((List.finRange 61).map fun i =>
        let count := stripHeight d W k / substripWidth i u + 1
        count + OneTurnStage.padding count).sum).sum := by
  simp only [GridJobs.jobs, GridJobs.stageJobs, List.length_flatMap, List.length_append,
    List.length_zipIdx, List.length_map, List.length_replicate, stripBlocks_length]

/-- Within a shape, enumerate the row intervals in frame order and then
the padding jobs. This arithmetic accessor also covers the empty final block. -/
def jobAt {m d : ℕ} (hd : d ≤ m) (u W k : ℕ) (i : Fin 61) (j : ℕ) :
    Option (GridJobs.Job m) :=
  let h := stripHeight d W k
  let b := substripWidth i u
  let n := h / b + 1
  if hj : j < n then
    some ⟨k, i, .block
      ⟨substripStart (stripStart d W k) b j, substripHeight h b j,
        substrip_fit (stripHeight_fit hd) (Nat.le_of_lt_succ hj)⟩ j⟩
  else if j < n + OneTurnStage.padding n then some ⟨k, i, .pad⟩ else none

theorem jobAt_eq {m d : ℕ} (hd : d ≤ m) (u W k : ℕ) (i : Fin 61) (j : ℕ) :
    jobAt hd u W k i j = (GridJobs.stageJobs hd u W k i)[j]? := by
  let xs := stripBlocks hd W (substripWidth i u) k
  let n := stripHeight d W k / substripWidth i u + 1
  have hlen : xs.length = n := stripBlocks_length ..
  have hpre : (xs.zipIdx.map fun (b, f) => (⟨k, i, .block b f⟩ : GridJobs.Job m)).length = n := by
    rw [List.length_map, List.length_zipIdx, hlen]
  change jobAt hd u W k i j = (xs.zipIdx.map (fun (b, f) => ⟨k, i, .block b f⟩) ++
    List.replicate (OneTurnStage.padding xs.length) ⟨k, i, .pad⟩)[j]?
  have hlen' : (xs.zipIdx.map (fun (b, f) => (⟨k, i, .block b f⟩ : GridJobs.Job m)) ++
      List.replicate (OneTurnStage.padding xs.length) (⟨k, i, .pad⟩ : GridJobs.Job m)).length =
      n + OneTurnStage.padding n := by rw [List.length_append, hpre, List.length_replicate, hlen]
  by_cases hj : j < n
  · have hj' : j < (xs.zipIdx.map fun (b, f) => (⟨k, i, .block b f⟩ : GridJobs.Job m)).length :=
      hpre.symm ▸ hj
    have hp : j < n + OneTurnStage.padding n := hj.trans_le (Nat.le_add_right ..)
    rw [List.getElem?_eq_getElem (hlen'.symm ▸ hp), List.getElem_append_left hj', List.getElem_map,
      List.getElem_zipIdx]
    simp only [jobAt, dite_eq_left (show j < stripHeight d W k / substripWidth i u + 1 from hj),
      Nat.zero_add, xs, stripBlocks, List.getElem_ofFn]
  · rw [List.getElem?_append_right (hpre.symm ▸ Nat.le_of_not_gt hj)]
    simp only [jobAt, dite_eq_right (show ¬j < stripHeight d W k / substripWidth i u + 1 from hj),
      hpre, hlen, List.getElem?_replicate]
    change (if j < n + OneTurnStage.padding n then some _ else none) =
      (if j - n < OneTurnStage.padding n then some _ else none)
    simp only [show j < n + OneTurnStage.padding n ↔ j - n < OneTurnStage.padding n by omega]

abbrev index : Fin 22 := 0
abbrev limit : Fin 22 := 1
abbrev dest : Fin 22 := 2
abbrev active : Fin 22 := 3
abbrev unit : Fin 22 := 4
abbrev superWidth : Fin 22 := 5
abbrev one : Fin 22 := 6
abbrev zero : Fin 22 := 7
abbrev thirtyone : Fin 22 := 8
abbrev sixtyone : Fin 22 := 9
abbrev four : Fin 22 := 10
abbrev five : Fin 22 := 11
abbrev strip : Fin 22 := 12
abbrev stage : Fin 22 := 13
abbrev start : Fin 22 := 14
abbrev height : Fin 22 := 15
abbrev width : Fin 22 := 16
abbrev count : Fin 22 := 17
abbrev pad : Fin 22 := 18
abbrev tmp : Fin 22 := 19

def widthLookup : List (ℕ × ℕ) → Code .standard 22
  | [] => .op (.const width 176)
  | (key, value) :: table => .seq (.op (.const width key))
      (.branch (.eq stage width) (.op (.const width value)) (widthLookup table))

def widthCode : Code .standard 22 := widthLookup widthTable

private theorem widthLookup_exec {w i : ℕ} (table : List (ℕ × ℕ)) (x : Data 22)
    (hi : x.regs stage = i) (hd : Fits w 176)
    (hfit : ∀ e ∈ table, Fits w e.1 ∧ Fits w e.2) :
    ExecWithin w (widthLookup table) x (x.set width (widthFactorOf i table)) (3 * table.length + 1) := by
  induction table generalizing x with
  | nil => exact ExecWithin.const hd
  | cons e table ih =>
    obtain ⟨k, v⟩ := e
    have hf := hfit _ List.mem_cons_self
    let y := x.set width k
    have hy : ExecWithin (B := .standard) w (.op (.const width k)) x y 1 := ExecWithin.const hf.1
    have hi' : y.regs stage = i := (Data.set_regs_of_ne (by decide) _).trans hi
    have hc : (Cond.eq stage width).Holds y ↔ i = k := by
      simp only [Cond.holds_eq, hi', y, Data.set_regs_self]
    by_cases h : i = k
    · have hv : ExecWithin (B := .standard) w (.op (.const width v)) y (x.set width v) 1 := by
        simpa only [y, Data.set_set] using (ExecWithin.const (B := .standard) (x := y) (d := width) hf.2 : ExecWithin w _ _ _ 1)
      change ExecWithin w _ _ (x.set width (if i = k then v else widthFactorOf i table)) _
      rw [ite_eq_left h]
      exact (hy.seq (ExecWithin.branch_pos (hc.mpr h) hv)).mono (by simp; omega)
    · have hr := ih y hi' (fun e he => hfit e (List.mem_cons_of_mem _ he))
      change ExecWithin w _ _ (x.set width (if i = k then v else widthFactorOf i table)) _
      rw [ite_eq_right h]
      rw [show y.set width (widthFactorOf i table) = x.set width (widthFactorOf i table)
        from Data.set_set ..] at hr
      exact (hy.seq (ExecWithin.branch_neg (mt hc.mp h) hr)).mono (by simp; omega)

private theorem width_exec {w i : ℕ} (x : Data 22) (hi : x.regs stage = i)
    (hw : Fits w 11264) :
    ExecWithin w widthCode x (x.set width (stageWidthFactor i)) 34 :=
  widthLookup_exec widthTable x hi (hw.of_le (by decide)) (fun e he => by
    have h : ∀ e ∈ widthTable, e.1 ≤ 11264 ∧ e.2 ≤ 11264 := by decide
    exact ⟨hw.of_le (h e he).1, hw.of_le (h e he).2⟩)

def clamp (r : Fin 22) : Code .standard 22 :=
  .branch (.lt active r) (ram[r ← active]) (ram[r ← r])

private theorem clamp_exec {w d j : ℕ} (x : Data 22) (r : Fin 22) (hd : x.regs active = d)
    (hj : x.regs r = j) :
    ExecWithin w (clamp r) x (x.set r (min d j)) 3 := by
  have ht : (Cond.lt active r).Holds x ↔ d < j := by simp [Cond.holds_lt, hd, hj]
  by_cases hl : d < j
  · have hc : ExecWithin w (ram[r ← active] : Code .standard 22) x (x.set r d) 1 := by
      rw [← hd]
      exact ExecWithin.copy
    rw [min_eq_left hl.le]
    exact (ExecWithin.branch_pos (ht.mpr hl) hc).mono (by decide)
  · have hc : ExecWithin w (ram[r ← r] : Code .standard 22) x (x.set r j) 1 := by
      rw [← hj]
      exact ExecWithin.copy
    rw [min_eq_right (by omega : j ≤ d)]
    exact ExecWithin.branch_neg (mt ht.mp hl) hc

def coordinates : Code .standard 22 := ram[
  strip ← index / sixtyone;
  stage ← index % sixtyone;
  start ← strip * superWidth;
  height ← start + superWidth ]

def counts : Code .standard 22 := ram[
  height ← height - start;
  width ← width * unit;
  count ← height / width;
  count ← count + one;
  tmp ← count % four;
  tmp ← five - tmp;
  pad ← tmp % four ]

def compute : Code .standard 22 :=
  .seq coordinates (.seq (clamp start) (.seq (clamp height) (.seq widthCode counts)))

def fields : List (Fin 22) := [strip, stage, start, height, width, count, pad]

def step : Code .standard 22 :=
  .seq compute (.seq (RAMDescriptorWriter.store dest one fields) (ram[index ← index + one]))

def code : Code .standard 22 := .loop (.lt index limit) step

def size (m W : ℕ) : ℕ := (m / W + 1) * 61

structure Registers (x : Data 22) (m d u W : ℕ) : Prop where
  stop : x.regs limit = size m W
  nActive : x.regs active = d
  widthUnit : x.regs unit = u
  stripWidth : x.regs superWidth = W
  constOne : x.regs one = 1
  constZero : x.regs zero = 0
  const31 : x.regs thirtyone = 31
  const61 : x.regs sixtyone = 61
  const4 : x.regs four = 4
  const5 : x.regs five = 5

private theorem Registers.frame {x y : Data 22} {m d u W : ℕ} (hx : Registers x m d u W)
    (hf : ∀ i : Fin 22, 1 ≤ i.val → i.val < 12 → i ≠ dest → y.regs i = x.regs i) :
    Registers y m d u W :=
  ⟨(hf limit (by decide) (by decide) (by decide)).trans hx.stop,
    (hf active (by decide) (by decide) (by decide)).trans hx.nActive,
    (hf unit (by decide) (by decide) (by decide)).trans hx.widthUnit,
    (hf superWidth (by decide) (by decide) (by decide)).trans hx.stripWidth,
    (hf one (by decide) (by decide) (by decide)).trans hx.constOne,
    (hf zero (by decide) (by decide) (by decide)).trans hx.constZero,
    (hf thirtyone (by decide) (by decide) (by decide)).trans hx.const31,
    (hf sixtyone (by decide) (by decide) (by decide)).trans hx.const61,
    (hf four (by decide) (by decide) (by decide)).trans hx.const4,
    (hf five (by decide) (by decide) (by decide)).trans hx.const5⟩

private theorem factor_bounds (i : ℕ) : 0 < stageWidthFactor i ∧ stageWidthFactor i ≤ 11264 := by
  have bounded (table : List (ℕ × ℕ))
      (h : ∀ e ∈ table, 0 < e.2 ∧ e.2 ≤ 11264) :
      0 < widthFactorOf i table ∧ widthFactorOf i table ≤ 11264 := by
    induction table with
    | nil => exact (by decide : 0 < (176 : ℕ) ∧ 176 ≤ 11264)
    | cons e table ih =>
      obtain ⟨key, value⟩ := e
      by_cases he : i = key
      · simpa only [widthFactorOf, List.foldr_cons, ite_eq_left he] using h (key, value) List.mem_cons_self
      · simpa only [widthFactorOf, List.foldr_cons, ite_eq_right he] using
          ih (fun e hm => h e (List.mem_cons_of_mem _ hm))
  exact bounded widthTable (by decide)

private theorem compute_exec {w m d u W j : ℕ} (x : Data 22) (hr : Registers x m d u W)
    (hd : d ≤ m) (hu : 0 < u) (hj : j < size m W) (hi : x.regs index = j)
    (hf : Fits w (m + W + 1)) (hw : Fits w (11264 * u)) :
    ∃ y, ExecWithin w compute x y 51 ∧ fields.map y.regs = rows m d u W j ∧ y.mem = x.mem ∧
      ∀ i : Fin 22, i.val < 12 → y.regs i = x.regs i := by
  let k := j / 61
  let i := j % 61
  let a := k * W
  let b := a + W
  let factor := stageWidthFactor i
  let h := min d b - min d a
  let t := factor * u
  let n := h / t + 1
  let p := n % 4
  have hkm : k ≤ m / W :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 61)).mpr hj)
  have hk : k ≤ m := hkm.trans (Nat.div_le_self ..)
  have ha : a ≤ m := (Nat.mul_le_mul_right W hkm).trans (Nat.div_mul_le_self ..)
  have hl : min d a ≤ min d b := min_le_min_left d (Nat.le_add_right _ _)
  have hd' : h ≤ m := (Nat.sub_le _ _).trans ((min_le_left ..).trans hd)
  have ht₀ : 0 < t := Nat.mul_pos (factor_bounds i).1 hu
  have hfactor : Fits w 11264 := hw.of_le (Nat.le_mul_of_pos_right _ hu)
  have hFit (v : ℕ) (hv : v ≤ m + W + 1) : Fits w v := hf.of_le hv
  have hkFit := hFit k (by omega)
  have hiFit : Fits w i := hfactor.of_le ((Nat.mod_lt j (by decide : 0 < 61)).le.trans (by decide))
  have haFit := hFit a (by omega)
  have hbFit := hFit b (by dsimp [b]; omega)
  let x₁ := (x.set strip k).set stage i |>.set start a |>.set height b
  have he₁ : ExecWithin w coordinates x x₁ 4 := by
    unfold coordinates
    ram_eval [x₁, k, i, a, b, hi, hr.const61, hr.stripWidth, hkFit, hiFit, haFit, hbFit]
  have h₁ (r : Fin 22) (hr : r.val < 12) : x₁.regs r = x.regs r := by
    have hne (s : Fin 22) (hs : 12 ≤ s.val) : r ≠ s := fun he => by
      have := congrArg Fin.val he
      omega
    simp only [x₁, Data.set_regs_of_ne (hne strip (by decide)), Data.set_regs_of_ne (hne stage (by decide)),
      Data.set_regs_of_ne (hne start (by decide)), Data.set_regs_of_ne (hne height (by decide))]
  let x₂ := x₁.set start (min d a)
  let x₃ := x₂.set height (min d b)
  let x₄ := x₃.set width factor
  have he₂ : ExecWithin w (clamp start) x₁ x₂ 3 :=
    clamp_exec x₁ start ((h₁ active (by decide)).trans hr.nActive) (by simp +decide [x₁])
  have he₃ : ExecWithin w (clamp height) x₂ x₃ 3 :=
    clamp_exec x₂ height (by simpa +decide [x₂] using (h₁ active (by decide)).trans hr.nActive)
      (by simp +decide [x₂, x₁])
  have he₄ : ExecWithin w widthCode x₃ x₄ 34 :=
    width_exec x₃ (by simp +decide [x₃, x₂, x₁]) hfactor
  have h₄ (r : Fin 22) (hr : r.val < 12) : x₄.regs r = x.regs r := by
    have hne (s : Fin 22) (hs : 12 ≤ s.val) : r ≠ s := fun he => by
      have := congrArg Fin.val he
      omega
    simpa only [x₄, x₃, x₂, Data.set_regs_of_ne (hne start (by decide)),
      Data.set_regs_of_ne (hne height (by decide)), Data.set_regs_of_ne (hne width (by decide))] using h₁ r hr
  have hc₁ := (h₄ unit (by decide)).trans hr.widthUnit
  have hc₂ := (h₄ one (by decide)).trans hr.constOne
  have hc₃ := (h₄ four (by decide)).trans hr.const4
  have hc₄ := (h₄ five (by decide)).trans hr.const5
  have hc₅ : x₄.regs start = min d a := by simp +decide [x₄, x₃, x₂]
  have hc₆ : x₄.regs height = min d b := by simp +decide [x₄, x₃]
  have hc₇ : x₄.regs width = factor := Data.set_regs_self ..
  have htFit : Fits w t := hw.of_le (Nat.mul_le_mul_right _ (factor_bounds i).2)
  have hhFit := hFit h (by omega)
  have hq := hFit (h / t) ((Nat.div_le_self ..).trans (by omega))
  have hn := hFit n (by have hh := Nat.div_le_self h t; dsimp [n]; omega)
  have hp : p < 4 := Nat.mod_lt _ (by decide)
  have hpf := hfactor.of_le (show p ≤ 11264 by omega)
  have hsub := hfactor.of_le (show 5 - p ≤ 11264 by omega)
  have hmod := hfactor.of_le (show (5 - p) % 4 ≤ 11264 by omega)
  let y := (x₄.set height h).set width t |>.set count (h / t) |>.set count n
    |>.set tmp p |>.set tmp (5 - p) |>.set pad ((5 - p) % 4)
  have hey : ExecWithin w counts x₄ y 7 := by
    unfold counts
    ram_eval [y, a, b, h, t, n, p, htFit, hhFit, hq, hn, hpf, hsub, hmod, hc₁, hc₂, hc₃, hc₄, hc₅,
      hc₆, hc₇, hl, ht₀]
  refine ⟨y, he₁.seq (he₂.seq (he₃.seq (he₄.seq hey))), ?_, rfl, ?_⟩
  · simp +decide [fields, y, x₄, x₃, x₂, x₁, rows, n, p, h, t, factor, a, b, k, i,
      stripStart, stripEnd, stripHeight, OneTurnStage.padding, Nat.add_mul]
  · intro r hr
    have hne (s : Fin 22) (hs : 12 ≤ s.val) : r ≠ s := fun he => by
      have := congrArg Fin.val he
      omega
    simpa only [y, Data.set_regs_of_ne (hne height (by decide)), Data.set_regs_of_ne (hne width (by decide)),
      Data.set_regs_of_ne (hne count (by decide)), Data.set_regs_of_ne (hne tmp (by decide)),
      Data.set_regs_of_ne (hne pad (by decide))] using h₄ r hr

/-- Write the compact strip/stage geometry in the order of the grid jobs. -/
theorem exec {w m d u W out : ℕ} (x : Data 22) (hr : Registers x m d u W)
    (hd : d ≤ m) (hu : 0 < u) (hi : x.regs index = 0) (ho : x.regs dest = out)
    (hf : Fits w (m + W + 1)) (hw : Fits w (11264 * u)) (hspace : Fits w (out + 7 * size m W)) :
    ∃ y, ExecWithin w code x y (69 * size m W + 2) ∧
      (∀ j < size m W, Block.HoldsList (out + j * 7) (rows m d u W j) y.mem) ∧
      ∀ a, a < out ∨ out + 7 * size m W ≤ a → y.mem a = x.mem a := by
  let n := size m W
  have hlen (j : ℕ) : ((List.range j).flatMap (rows m d u W)).length = j * 7 := by
    exact (RAMDescriptorWriter.records_length _ _ (rows_length m d u W)).trans
      (congrArg (· * 7) List.length_range)
  have hbody (y : Data 22) (hy : Registers y m d u W) (hj : y.regs index < n)
      (hp : y.regs dest = out + ((List.range (y.regs index)).flatMap (rows m d u W)).length) :
      let j := y.regs index
      let p := y.regs dest
      ∃ z, ExecWithin w step y z 67 ∧ Registers z m d u W ∧ z.regs index = j + 1 ∧
        z.regs dest = p + (rows m d u W j).length ∧ Block.HoldsList p (rows m d u W j) z.mem ∧
        ∀ a, a < p ∨ p + (rows m d u W j).length ≤ a → z.mem a = y.mem a := by
    let j := y.regs index
    let p := y.regs dest
    obtain ⟨t, ht, htfields, htmem, htreg⟩ := compute_exec (j := j) y hy hd hu hj rfl hf hw
    have hfit : Fits w (p + fields.length) := hspace.of_le (by
      rw [hlen] at hp
      change p = out + j * 7 at hp
      change p + 7 ≤ out + 7 * n
      omega)
    have ht1 := (htreg one (by decide)).trans hy.constOne
    obtain ⟨s, hs, hsd, hsh, hsf, hsr⟩ := RAMDescriptorWriter.store_exec dest one t fields
      (htreg dest (by decide)) ht1 (by decide) (by decide) hfit
    have hsidx : s.regs index = j := (hsr index (by decide)).trans (htreg index (by decide))
    have hs1 := (hsr one (by decide)).trans ht1
    have hjFit : Fits w (j + 1) := hspace.of_le (by change j + 1 ≤ out + 7 * n; omega)
    let z := s.set index (j + 1)
    have hz : ExecWithin w (ram[index ← index + one] : Code .standard 22) s z 1 := by
      ram_eval [z, hsidx, hs1, hjFit]
    have hzr : Registers z m d u W := hy.frame (fun i hi hi' hne => by
      have hn : i ≠ index := fun he => by subst i; change 1 ≤ 0 at hi; omega
      change (s.set index (j + 1)).regs i = y.regs i
      rw [Data.set_regs_of_ne hn, hsr i hne, htreg i hi'])
    refine ⟨z, ht.seq (hs.seq hz), hzr, Data.set_regs_self .., ?_, htfields ▸ hsh, ?_⟩
    · simpa only [rows_length, show fields.length = 7 from rfl, z,
        Data.set_regs_of_ne (by decide : dest ≠ index)] using hsd
    · simpa only [rows_length, show fields.length = 7 from rfl, htmem, show z.mem = s.mem from rfl] using hsf
  obtain ⟨z, hz, _, _, hhold, hframe⟩ := RAMDescriptorWriter.stream_exec index limit dest step
    (rows m d u W) (fun y => Registers y m d u W) x hr hi ho (fun _ h => h.stop) hbody
  refine ⟨z, hz, ?_, by simpa only [hlen (size m W), Nat.mul_comm (size m W) 7] using hframe⟩
  intro j hj
  have hh := (RAMDescriptorWriter.holds_records_iff _ (rows_length m d u W)).mp hhold
    ⟨j, by simpa only [List.length_range] using hj⟩
  simpa only [List.get_eq_getElem, List.getElem_range] using hh

def rowsFor (table : List (ℕ × ℕ)) (_m d u W k : ℕ) : List ℕ :=
  let strip := k / 61
  let stage := k % 61
  let start := stripStart d W strip
  let h := stripHeight d W strip
  let width := widthFactorOf stage table * u
  let count := h / width + 1
  [strip, stage, start, h, width, count, OneTurnStage.padding count]

theorem rows_lengthFor (table : List (ℕ × ℕ)) (m d u W k : ℕ) : (rowsFor table m d u W k).length = 7 := rfl

theorem rows_atFor (table : List (ℕ × ℕ)) (m d u W k : ℕ) (i : Fin 61) :
    rowsFor table m d u W (k * 61 + i.val) =
      let count := stripHeight d W k / (widthFactorOf i.val table * u) + 1
      [k, i.val, stripStart d W k, stripHeight d W k, widthFactorOf i.val table * u, count,
        OneTurnStage.padding count] := by
  have hd : (k * 61 + i.val) / 61 = k := by have := i.isLt; omega
  have hm : (k * 61 + i.val) % 61 = i.val := by omega
  simp only [rowsFor, hd, hm]

theorem grid_countFor {m d : ℕ} (hd : d ≤ m) (table : List (ℕ × ℕ)) (u W : ℕ) :
    (GridJobs.jobsFor hd (fun i => widthFactorOf i.val table * u) W).length =
      ((List.range (m / W + 1)).map fun k => ((List.finRange 61).map fun i =>
        let count := stripHeight d W k / (widthFactorOf i.val table * u) + 1
        count + OneTurnStage.padding count).sum).sum := by
  simp only [GridJobs.jobsFor, GridJobs.stageJobsFor, List.length_flatMap, List.length_append,
    List.length_zipIdx, List.length_map, List.length_replicate, stripBlocks_length]

/-- Within a shape, enumerate the row intervals in frame order and then
the padding jobs. This arithmetic accessor also covers the empty final block. -/
def jobAtFor {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) (W k : ℕ) (i : Fin 61) (j : ℕ) :
    Option (GridJobs.Job m) :=
  let h := stripHeight d W k
  let b := width i
  let n := h / b + 1
  if hj : j < n then
    some ⟨k, i, .block
      ⟨substripStart (stripStart d W k) b j, substripHeight h b j,
        substrip_fit (stripHeight_fit hd) (Nat.le_of_lt_succ hj)⟩ j⟩
  else if j < n + OneTurnStage.padding n then some ⟨k, i, .pad⟩ else none

theorem jobAt_eqFor {m d : ℕ} (hd : d ≤ m) (width : Fin 61 → ℕ) (W k : ℕ) (i : Fin 61) (j : ℕ) :
    jobAtFor hd width W k i j = (GridJobs.stageJobsFor hd width W k i)[j]? := by
  let xs := stripBlocks hd W (width i) k
  let n := stripHeight d W k / (width i) + 1
  have hlen : xs.length = n := stripBlocks_length ..
  have hpre : (xs.zipIdx.map fun (b, f) => (⟨k, i, .block b f⟩ : GridJobs.Job m)).length = n := by
    rw [List.length_map, List.length_zipIdx, hlen]
  change jobAtFor hd width W k i j = (xs.zipIdx.map (fun (b, f) => ⟨k, i, .block b f⟩) ++
    List.replicate (OneTurnStage.padding xs.length) ⟨k, i, .pad⟩)[j]?
  have hlen' : (xs.zipIdx.map (fun (b, f) => (⟨k, i, .block b f⟩ : GridJobs.Job m)) ++
      List.replicate (OneTurnStage.padding xs.length) (⟨k, i, .pad⟩ : GridJobs.Job m)).length =
      n + OneTurnStage.padding n := by rw [List.length_append, hpre, List.length_replicate, hlen]
  by_cases hj : j < n
  · have hj' : j < (xs.zipIdx.map fun (b, f) => (⟨k, i, .block b f⟩ : GridJobs.Job m)).length :=
      hpre.symm ▸ hj
    have hp : j < n + OneTurnStage.padding n := hj.trans_le (Nat.le_add_right ..)
    rw [List.getElem?_eq_getElem (hlen'.symm ▸ hp), List.getElem_append_left hj', List.getElem_map,
      List.getElem_zipIdx]
    simp only [jobAtFor, dite_eq_left (show j < stripHeight d W k / (width i) + 1 from hj),
      Nat.zero_add, xs, stripBlocks, List.getElem_ofFn]
  · rw [List.getElem?_append_right (hpre.symm ▸ Nat.le_of_not_gt hj)]
    simp only [jobAtFor, dite_eq_right (show ¬j < stripHeight d W k / (width i) + 1 from hj),
      hpre, hlen, List.getElem?_replicate]
    change (if j < n + OneTurnStage.padding n then some _ else none) =
      (if j - n < OneTurnStage.padding n then some _ else none)
    simp only [show j < n + OneTurnStage.padding n ↔ j - n < OneTurnStage.padding n by omega]

def computeFor (table : List (ℕ × ℕ)) : Code .standard 22 :=
  .seq coordinates (.seq (clamp start) (.seq (clamp height) (.seq (widthLookup table) counts)))

def stepFor (table : List (ℕ × ℕ)) : Code .standard 22 :=
  .seq (computeFor table) (.seq (RAMDescriptorWriter.store dest one fields) (ram[index ← index + one]))

def codeFor (table : List (ℕ × ℕ)) : Code .standard 22 := .loop (.lt index limit) (stepFor table)

private theorem factor_boundsFor (table : List (ℕ × ℕ)) (cap : ℕ) (hcap : 176 ≤ cap)
    (hbound : ∀ e ∈ table, e.1 ≤ cap ∧ 0 < e.2 ∧ e.2 ≤ cap) (i : ℕ) :
    0 < widthFactorOf i table ∧ widthFactorOf i table ≤ cap := by
  induction table with
  | nil => exact ⟨by change 0 < 176; decide, hcap⟩
  | cons e table ih =>
    obtain ⟨key, value⟩ := e
    by_cases he : i = key
    · simpa only [widthFactorOf, List.foldr_cons, ite_eq_left he] using (hbound _ List.mem_cons_self).2
    · simpa only [widthFactorOf, List.foldr_cons, ite_eq_right he] using
        ih (fun e hm => hbound e (List.mem_cons_of_mem _ hm))

private theorem compute_execFor {w m d u W j : ℕ} (table : List (ℕ × ℕ)) (cap : ℕ)
    (hcap : 176 ≤ cap) (hbound : ∀ e ∈ table, e.1 ≤ cap ∧ 0 < e.2 ∧ e.2 ≤ cap)
    (x : Data 22) (hr : Registers x m d u W)
    (hd : d ≤ m) (hu : 0 < u) (hj : j < size m W) (hi : x.regs index = j)
    (hf : Fits w (m + W + 1)) (hw : Fits w (cap * u)) :
    ∃ y, ExecWithin w (computeFor table) x y (3 * table.length + 18) ∧ fields.map y.regs = rowsFor table m d u W j ∧ y.mem = x.mem ∧
      ∀ i : Fin 22, i.val < 12 → y.regs i = x.regs i := by
  let k := j / 61
  let i := j % 61
  let a := k * W
  let b := a + W
  let factor := widthFactorOf i table
  let h := min d b - min d a
  let t := factor * u
  let n := h / t + 1
  let p := n % 4
  have hkm : k ≤ m / W :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 61)).mpr hj)
  have hk : k ≤ m := hkm.trans (Nat.div_le_self ..)
  have ha : a ≤ m := (Nat.mul_le_mul_right W hkm).trans (Nat.div_mul_le_self ..)
  have hl : min d a ≤ min d b := min_le_min_left d (Nat.le_add_right _ _)
  have hd' : h ≤ m := (Nat.sub_le _ _).trans ((min_le_left ..).trans hd)
  have ht₀ : 0 < t := Nat.mul_pos (factor_boundsFor table cap hcap hbound i).1 hu
  have hfactor : Fits w cap := hw.of_le (Nat.le_mul_of_pos_right _ hu)
  have hFit (v : ℕ) (hv : v ≤ m + W + 1) : Fits w v := hf.of_le hv
  have hkFit := hFit k (by omega)
  have hiFit : Fits w i := hfactor.of_le ((Nat.mod_lt j (by decide : 0 < 61)).le.trans ((by decide : 61 ≤ 176).trans hcap))
  have haFit := hFit a (by omega)
  have hbFit := hFit b (by dsimp [b]; omega)
  let x₁ := (x.set strip k).set stage i |>.set start a |>.set height b
  have he₁ : ExecWithin w coordinates x x₁ 4 := by
    unfold coordinates
    ram_eval [x₁, k, i, a, b, hi, hr.const61, hr.stripWidth, hkFit, hiFit, haFit, hbFit]
  have h₁ (r : Fin 22) (hr : r.val < 12) : x₁.regs r = x.regs r := by
    have hne (s : Fin 22) (hs : 12 ≤ s.val) : r ≠ s := fun he => by
      have := congrArg Fin.val he
      omega
    simp only [x₁, Data.set_regs_of_ne (hne strip (by decide)), Data.set_regs_of_ne (hne stage (by decide)),
      Data.set_regs_of_ne (hne start (by decide)), Data.set_regs_of_ne (hne height (by decide))]
  let x₂ := x₁.set start (min d a)
  let x₃ := x₂.set height (min d b)
  let x₄ := x₃.set width factor
  have he₂ : ExecWithin w (clamp start) x₁ x₂ 3 :=
    clamp_exec x₁ start ((h₁ active (by decide)).trans hr.nActive) (by simp +decide [x₁])
  have he₃ : ExecWithin w (clamp height) x₂ x₃ 3 :=
    clamp_exec x₂ height (by simpa +decide [x₂] using (h₁ active (by decide)).trans hr.nActive)
      (by simp +decide [x₂, x₁])
  have he₄ : ExecWithin w (widthLookup table) x₃ x₄ (3 * table.length + 1) :=
    widthLookup_exec table x₃ (by simp +decide [x₃, x₂, x₁]) (hfactor.of_le hcap)
      (fun e he => ⟨hfactor.of_le (hbound e he).1, hfactor.of_le (hbound e he).2.2⟩)
  have h₄ (r : Fin 22) (hr : r.val < 12) : x₄.regs r = x.regs r := by
    have hne (s : Fin 22) (hs : 12 ≤ s.val) : r ≠ s := fun he => by
      have := congrArg Fin.val he
      omega
    simpa only [x₄, x₃, x₂, Data.set_regs_of_ne (hne start (by decide)),
      Data.set_regs_of_ne (hne height (by decide)), Data.set_regs_of_ne (hne width (by decide))] using h₁ r hr
  have hc₁ := (h₄ unit (by decide)).trans hr.widthUnit
  have hc₂ := (h₄ one (by decide)).trans hr.constOne
  have hc₃ := (h₄ four (by decide)).trans hr.const4
  have hc₄ := (h₄ five (by decide)).trans hr.const5
  have hc₅ : x₄.regs start = min d a := by simp +decide [x₄, x₃, x₂]
  have hc₆ : x₄.regs height = min d b := by simp +decide [x₄, x₃]
  have hc₇ : x₄.regs width = factor := Data.set_regs_self ..
  have htFit : Fits w t := hw.of_le (Nat.mul_le_mul_right _ (factor_boundsFor table cap hcap hbound i).2)
  have hhFit := hFit h (by omega)
  have hq := hFit (h / t) ((Nat.div_le_self ..).trans (by omega))
  have hn := hFit n (by have hh := Nat.div_le_self h t; dsimp [n]; omega)
  have hp : p < 4 := Nat.mod_lt _ (by decide)
  have hpf := hfactor.of_le (show p ≤ cap by omega)
  have hsub := hfactor.of_le (show 5 - p ≤ cap by omega)
  have hmod := hfactor.of_le (show (5 - p) % 4 ≤ cap by omega)
  let y := (x₄.set height h).set width t |>.set count (h / t) |>.set count n
    |>.set tmp p |>.set tmp (5 - p) |>.set pad ((5 - p) % 4)
  have hey : ExecWithin w counts x₄ y 7 := by
    unfold counts
    ram_eval [y, a, b, h, t, n, p, htFit, hhFit, hq, hn, hpf, hsub, hmod, hc₁, hc₂, hc₃, hc₄, hc₅,
      hc₆, hc₇, hl, ht₀]
  have hrun : ExecWithin w (computeFor table) x y (3 * table.length + 18) := by
    unfold computeFor
    exact (he₁.seq (he₂.seq (he₃.seq (he₄.seq hey)))).mono (by omega)
  refine ⟨y, hrun, ?_, rfl, ?_⟩
  · simp +decide [fields, y, x₄, x₃, x₂, x₁, rowsFor, n, p, h, t, factor, a, b, k, i,
      stripStart, stripEnd, stripHeight, OneTurnStage.padding, Nat.add_mul]
  · intro r hr
    have hne (s : Fin 22) (hs : 12 ≤ s.val) : r ≠ s := fun he => by
      have := congrArg Fin.val he
      omega
    simpa only [y, Data.set_regs_of_ne (hne height (by decide)), Data.set_regs_of_ne (hne width (by decide)),
      Data.set_regs_of_ne (hne count (by decide)), Data.set_regs_of_ne (hne tmp (by decide)),
      Data.set_regs_of_ne (hne pad (by decide))] using h₄ r hr

/-- Write the compact strip/stage geometry in the order of the grid jobs. -/
theorem execFor {w m d u W out : ℕ} (table : List (ℕ × ℕ)) (cap : ℕ)
    (hcap : 176 ≤ cap) (hbound : ∀ e ∈ table, e.1 ≤ cap ∧ 0 < e.2 ∧ e.2 ≤ cap)
    (x : Data 22) (hr : Registers x m d u W)
    (hd : d ≤ m) (hu : 0 < u) (hi : x.regs index = 0) (ho : x.regs dest = out)
    (hf : Fits w (m + W + 1)) (hw : Fits w (cap * u)) (hspace : Fits w (out + 7 * size m W)) :
    ∃ y, ExecWithin w (codeFor table) x y ((3 * table.length + 36) * size m W + 2) ∧
      (∀ j < size m W, Block.HoldsList (out + j * 7) (rowsFor table m d u W j) y.mem) ∧
      ∀ a, a < out ∨ out + 7 * size m W ≤ a → y.mem a = x.mem a := by
  let n := size m W
  have hlen (j : ℕ) : ((List.range j).flatMap (rowsFor table m d u W)).length = j * 7 := by
    exact (RAMDescriptorWriter.records_length _ _ (rows_lengthFor table m d u W)).trans
      (congrArg (· * 7) List.length_range)
  have hbody (y : Data 22) (hy : Registers y m d u W) (hj : y.regs index < n)
      (hp : y.regs dest = out + ((List.range (y.regs index)).flatMap (rowsFor table m d u W)).length) :
      let j := y.regs index
      let p := y.regs dest
      ∃ z, ExecWithin w (stepFor table) y z (3 * table.length + 34) ∧ Registers z m d u W ∧ z.regs index = j + 1 ∧
        z.regs dest = p + (rowsFor table m d u W j).length ∧ Block.HoldsList p (rowsFor table m d u W j) z.mem ∧
        ∀ a, a < p ∨ p + (rowsFor table m d u W j).length ≤ a → z.mem a = y.mem a := by
    let j := y.regs index
    let p := y.regs dest
    obtain ⟨t, ht, htfields, htmem, htreg⟩ := compute_execFor (j := j) table cap hcap hbound y hy hd hu hj rfl hf hw
    have hfit : Fits w (p + fields.length) := hspace.of_le (by
      rw [hlen] at hp
      change p = out + j * 7 at hp
      change p + 7 ≤ out + 7 * n
      omega)
    have ht1 := (htreg one (by decide)).trans hy.constOne
    obtain ⟨s, hs, hsd, hsh, hsf, hsr⟩ := RAMDescriptorWriter.store_exec dest one t fields
      (htreg dest (by decide)) ht1 (by decide) (by decide) hfit
    have hsidx : s.regs index = j := (hsr index (by decide)).trans (htreg index (by decide))
    have hs1 := (hsr one (by decide)).trans ht1
    have hjFit : Fits w (j + 1) := hspace.of_le (by change j + 1 ≤ out + 7 * n; omega)
    let z := s.set index (j + 1)
    have hz : ExecWithin w (ram[index ← index + one] : Code .standard 22) s z 1 := by
      ram_eval [z, hsidx, hs1, hjFit]
    have hzr : Registers z m d u W := hy.frame (fun i hi hi' hne => by
      have hn : i ≠ index := fun he => by subst i; change 1 ≤ 0 at hi; omega
      change (s.set index (j + 1)).regs i = y.regs i
      rw [Data.set_regs_of_ne hn, hsr i hne, htreg i hi'])
    refine ⟨z, (ht.seq (hs.seq hz)).mono (by change 3 * table.length + 18 + (2 * fields.length + 1 + 1) ≤ _; rw [show fields.length = 7 from rfl]), hzr, Data.set_regs_self .., ?_, htfields ▸ hsh, ?_⟩
    · simpa only [rows_lengthFor, show fields.length = 7 from rfl, z,
        Data.set_regs_of_ne (by decide : dest ≠ index)] using hsd
    · simpa only [rows_lengthFor, show fields.length = 7 from rfl, htmem, show z.mem = s.mem from rfl] using hsf
  obtain ⟨z, hz, _, _, hhold, hframe⟩ := RAMDescriptorWriter.stream_exec index limit dest (stepFor table)
    (rowsFor table m d u W) (fun y => Registers y m d u W) x hr hi ho (fun _ h => h.stop) hbody
  refine ⟨z, hz, ?_, by simpa only [hlen (size m W), Nat.mul_comm (size m W) 7] using hframe⟩
  intro j hj
  have hh := (RAMDescriptorWriter.holds_records_iff _ (rows_lengthFor table m d u W)).mp hhold
    ⟨j, by simpa only [List.length_range] using hj⟩
  simpa only [List.get_eq_getElem, List.getElem_range] using hh

end Rubik.Cube.Slotnet61.GridShape
