module

public import Rubik.Slotnet61GeometryFields
public import Rubik.RAMDescriptorWriter
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Compute one selector header from its depth, block, and letter indices. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.SelectorHeaderWriter

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass GeometryEnumeration

attribute [local irreducible] letters

abbrev dest : Fin 43 := 0
abbrev zero : Fin 43 := 1
abbrev one : Fin 43 := 2
abbrev two : Fin 43 := 3
abbrev four : Fin 43 := 4
abbrev six : Fin 43 := 5
abbrev colors : Fin 43 := 6
abbrev alphabet : Fin 43 := 7
abbrev orbits : Fin 43 := 8
abbrev onWord : Fin 43 := 9
abbrev offWord : Fin 43 := 10
abbrev side : Fin 43 := 11
abbrev raw : Fin 43 := 12
abbrev routes : Fin 43 := 13
abbrev depth : Fin 43 := 14
abbrev candidate : Fin 43 := 15
abbrev terms : Fin 43 := 16
abbrev offset : Fin 43 := 17
abbrev stage : Fin 43 := 18
abbrev first : Fin 43 := 19
abbrev column : Fin 43 := 20
abbrev columnRank : Fin 43 := 21
abbrev score : Fin 43 := 22
abbrev unsetWord : Fin 43 := 23
abbrev cacheBase : Fin 43 := 24
abbrev termBase : Fin 43 := 25
abbrev selectorBase : Fin 43 := 26
abbrev rankBase : Fin 43 := 27
abbrev fixedBase : Fin 43 := 28
abbrev orbitLast : Fin 43 := 29
abbrev cacheAddr : Fin 43 := 30
abbrev choiceAddr : Fin 43 := 31
abbrev termAddr : Fin 43 := 32
abbrev selectorAddr : Fin 43 := 33
abbrev beforeColumn : Fin 43 := 34
abbrev isRow : Fin 43 := 35
abbrev trialIndex : Fin 43 := 36
abbrev lastOffset : Fin 43 := 37

def orderCode : Code .standard 43 :=
  .branch (.lt depth column) (ram[beforeColumn ← one]) (ram[beforeColumn ← zero])

def choiceCode : Code .standard 43 :=
  .branch (.eq depth column) (ram[choiceAddr ← fixedBase + candidate; isRow ← zero])
    (ram[choiceAddr ← rankBase + column; isRow ← one])

def orbitAddress : Code .standard 43 := ram[
  orbitLast ← column * side;
  orbitLast ← orbitLast + depth;
  orbitLast ← orbitLast * colors;
  orbitLast ← orbitLast + raw;
  lastOffset ← colors - one;
  orbitLast ← orbitLast + lastOffset ]

def scoreAddress : Code .standard 43 := ram[
  cacheAddr ← stage * side;
  cacheAddr ← cacheAddr + first;
  cacheAddr ← cacheAddr * side;
  cacheAddr ← cacheAddr + column;
  cacheAddr ← cacheAddr * alphabet;
  cacheAddr ← cacheAddr + columnRank;
  cacheAddr ← cacheAddr + cacheBase ]

def trialAddresses : Code .standard 43 := ram[
  trialIndex ← terms * candidate;
  trialIndex ← trialIndex + offset;
  termAddr ← four * trialIndex;
  termAddr ← termAddr + termBase;
  selectorAddr ← two * trialIndex;
  selectorAddr ← selectorAddr + selectorBase ]

def addresses : Code .standard 43 := .seq orbitAddress (.seq scoreAddress trialAddresses)

def fields : List (Fin 43) :=
  [zero, colors, orbitLast, one, six, zero, beforeColumn, columnRank, candidate, alphabet, orbits,
    routes, termAddr, selectorAddr, cacheAddr, choiceAddr, columnRank, isRow, score, stage, unsetWord,
    onWord, offWord, one, two]

def code : Code .standard 43 := .seq addresses (.seq orderCode
  (.seq choiceCode (RAMDescriptorWriter.store dest one fields)))

structure Parameters where
  m : ℕ
  raw : ℕ
  table : ℕ
  origin : ℕ
  depth : ℕ
  candidate : ℕ
  terms : ℕ
  offset : ℕ
  stage : Fin 61
  first : ℕ
  column : ℕ
  columnRank : ℕ
  score : ℕ

def Parameters.termBase (p : Parameters) :=
  termStart p.origin p.m + p.depth * (4 * depthCapacity p.m)
def Parameters.selectorBase (p : Parameters) :=
  selectorStart p.origin p.m + p.depth * (2 * depthCapacity p.m)
def Parameters.trial (p : Parameters) := p.terms * p.candidate + p.offset
def Parameters.orbitEnd (p : Parameters) := p.raw + 24 * (p.column * p.m + p.depth) + 23
def Parameters.cache (p : Parameters) :=
  cacheStart p.origin p.m + (((p.stage.val * p.m + p.first) * p.m + p.column) * letters + p.columnRank)
def Parameters.choice (p : Parameters) :=
  if p.column = p.depth then p.origin + 4 * p.m + p.candidate else p.origin + 3 * p.m + p.column
def Parameters.words (p : Parameters) :=
  selectorWords p.m p.raw p.table p.origin p.depth p.candidate p.terms p.offset p.stage.val p.first
    p.column p.columnRank p.score

structure Registers (x : Data 43) (p : Parameters) : Prop where
  c0 : x.regs zero = 0
  c1 : x.regs one = 1
  c2 : x.regs two = 2
  c4 : x.regs four = 4
  c6 : x.regs six = 6
  c24 : x.regs colors = 24
  cLetters : x.regs alphabet = letters
  cOrbit : x.regs orbits = 6 ^ 24
  cOn : x.regs onWord = on
  cOff : x.regs offWord = off
  hSide : x.regs side = p.m
  hRaw : x.regs raw = p.raw
  hRoutes : x.regs routes = p.table
  hDepth : x.regs depth = p.depth
  hCandidate : x.regs candidate = p.candidate
  hTerms : x.regs terms = p.terms
  hOffset : x.regs offset = p.offset
  hStage : x.regs stage = p.stage.val
  hFirst : x.regs first = p.first
  hColumn : x.regs column = p.column
  hRank : x.regs columnRank = p.columnRank
  hScore : x.regs score = p.score
  hUnset : x.regs unsetWord = unset p.stage
  hCache : x.regs cacheBase = cacheStart p.origin p.m
  hTerm : x.regs termBase = p.termBase
  hSelector : x.regs selectorBase = p.selectorBase
  hRankBase : x.regs rankBase = p.origin + 3 * p.m
  hFixed : x.regs fixedBase = p.origin + 4 * p.m

structure Space (w : ℕ) (p : Parameters) : Prop where
  raw : Fits w p.orbitEnd
  cache : Fits w p.cache
  term : Fits w (p.termBase + 4 * p.trial)
  selector : Fits w (p.selectorBase + 2 * p.trial)
  choice : Fits w p.choice

private theorem orbit_exec {w : ℕ} (p : Parameters) (x : Data 43) (hr : Registers x p)
    (hs : Fits w p.orbitEnd) :
    ∃ y, ExecWithin w orbitAddress x y 6 ∧ y.regs orbitLast = p.orbitEnd ∧ y.mem = x.mem ∧
      ∀ i : Fin 43, i ≠ orbitLast → i ≠ lastOffset → y.regs i = x.regs i := by
  let o := p.column * p.m + p.depth
  have h₁ : Fits w (p.column * p.m) := hs.of_le (by unfold Parameters.orbitEnd; omega)
  have h₂ : Fits w o := hs.of_le (by unfold Parameters.orbitEnd; dsimp [o]; omega)
  have h₃ : Fits w (o * 24) := hs.of_le (by unfold Parameters.orbitEnd; dsimp [o]; omega)
  have h₄ : Fits w (o * 24 + p.raw) := hs.of_le (by unfold Parameters.orbitEnd; dsimp [o]; omega)
  have h₅ : Fits w 23 := hs.of_le (by unfold Parameters.orbitEnd; omega)
  have h₆ : o * 24 + p.raw + 23 = p.orbitEnd := by unfold Parameters.orbitEnd o; ring
  let y := (x.set orbitLast (p.column * p.m)).set orbitLast o |>.set orbitLast (o * 24)
    |>.set orbitLast (o * 24 + p.raw) |>.set lastOffset 23 |>.set orbitLast p.orbitEnd
  have he : ExecWithin w orbitAddress x y 6 := by
    unfold orbitAddress
    ram_eval [y, o, hr.hColumn, hr.hSide, hr.hDepth, hr.c24, hr.hRaw, hr.c1,
      h₁, h₂, h₃, h₄, h₅, h₆, hs]
  exact ⟨y, he, by simp [y], rfl, fun i hi hj => by simp only [y, Data.set_regs_of_ne hi, Data.set_regs_of_ne hj]⟩

private theorem score_exec {w m stage first col rank alpha base : ℕ} (x : Data 43)
    (hm : 0 < m) (ha : 0 < alpha) (hs : x.regs side = m)
    (hstage : x.regs SelectorHeaderWriter.stage = stage) (hf : x.regs SelectorHeaderWriter.first = first)
    (hc : x.regs column = col) (hr : x.regs columnRank = rank) (hal : x.regs alphabet = alpha)
    (hb : x.regs cacheBase = base) (hfit : Fits w (base + (((stage * m + first) * m + col) * alpha + rank))) :
    let addr := base + (((stage * m + first) * m + col) * alpha + rank)
    ∃ y, ExecWithin w scoreAddress x y 7 ∧ y.regs cacheAddr = addr ∧ y.mem = x.mem ∧
      ∀ i : Fin 43, i ≠ cacheAddr → y.regs i = x.regs i := by
  intro addr
  let t := stage * m + first
  let c := t * m + col
  let v := c * alpha + rank
  have hvc : c ≤ v := (Nat.le_mul_of_pos_right _ ha).trans (Nat.le_add_right ..)
  have hct : t ≤ c := (Nat.le_mul_of_pos_right _ hm).trans (Nat.le_add_right ..)
  have hv : Fits w v := hfit.of_le (Nat.le_add_left ..)
  have ht := hv.of_le (hct.trans hvc)
  have hst := ht.of_le (show stage * m ≤ t from Nat.le_add_right ..)
  have hcc := hv.of_le hvc
  have htm := hcc.of_le (show t * m ≤ c from Nat.le_add_right ..)
  have hcl := hv.of_le (show c * alpha ≤ v from Nat.le_add_right ..)
  have heq : v + base = addr := Nat.add_comm ..
  let y := (x.set cacheAddr (stage * m)).set cacheAddr t |>.set cacheAddr (t * m)
    |>.set cacheAddr c |>.set cacheAddr (c * alpha) |>.set cacheAddr v |>.set cacheAddr addr
  have he : ExecWithin w scoreAddress x y 7 := by
    unfold scoreAddress
    ram_eval [y, t, c, v, hs, hstage, hf, hc, hr, hal, hb, hst, ht, htm, hcc, hcl, hv, heq, hfit]
  exact ⟨y, he, by simp [y], rfl, fun i hi => by simp only [y, Data.set_regs_of_ne hi]⟩

private theorem trial_exec {w n c o t s : ℕ} (x : Data 43)
    (ht : x.regs termBase = t) (hs : x.regs selectorBase = s)
    (hn : x.regs terms = n) (hc : x.regs candidate = c) (ho : x.regs offset = o)
    (h4 : x.regs four = 4) (h2 : x.regs two = 2)
    (hterm : Fits w (t + 4 * (n * c + o))) (hsel : Fits w (s + 2 * (n * c + o))) :
    ∃ y, ExecWithin w trialAddresses x y 6 ∧ y.regs termAddr = t + 4 * (n * c + o) ∧
      y.regs selectorAddr = s + 2 * (n * c + o) ∧ y.mem = x.mem ∧
      ∀ i : Fin 43, i ≠ trialIndex → i ≠ termAddr → i ≠ selectorAddr → y.regs i = x.regs i := by
  let k := n * c + o
  have hk : Fits w (n * c + o) := hterm.of_le (by omega)
  have hkm := hk.of_le (Nat.le_add_right (n * c) o)
  have hkt := hterm.of_le (Nat.le_add_left (4 * (n * c + o)) t)
  have hks := hsel.of_le (Nat.le_add_left (2 * (n * c + o)) s)
  have hTermSum : 4 * (n * c + o) + t = t + 4 * (n * c + o) := Nat.add_comm ..
  have hSelSum : 2 * (n * c + o) + s = s + 2 * (n * c + o) := Nat.add_comm ..
  let y := (x.set trialIndex (n * c)).set trialIndex k |>.set termAddr (4 * k)
    |>.set termAddr (t + 4 * k) |>.set selectorAddr (2 * k) |>.set selectorAddr (s + 2 * k)
  have he : ExecWithin w trialAddresses x y 6 := by
    unfold trialAddresses
    ram_eval [y, k, hn, hc, ho, h4, h2, ht, hs, hkm, hk, hkt, hks, hterm, hsel, hTermSum, hSelSum]
  exact ⟨y, he, by simp +decide [y, k], by simp [y, k], rfl, fun i hi hj hk => by
    simp only [y, Data.set_regs_of_ne hi, Data.set_regs_of_ne hj, Data.set_regs_of_ne hk]⟩

private theorem address_exec {w : ℕ} (p : Parameters) (x : Data 43) (hr : Registers x p)
    (hs : Space w p) (hm : 0 < p.m) :
    ∃ y, ExecWithin w addresses x y 19 ∧
      y.regs orbitLast = p.orbitEnd ∧ y.regs cacheAddr = p.cache ∧
      y.regs termAddr = p.termBase + 4 * p.trial ∧ y.regs selectorAddr = p.selectorBase + 2 * p.trial ∧
      y.mem = x.mem ∧ ∀ i : Fin 43, i.val < 29 → y.regs i = x.regs i := by
  obtain ⟨a, ha, hao, ham, har⟩ := orbit_exec p x hr hs.raw
  have hletters : 0 < letters := by rw [letters_eq]; exact Fintype.card_pos
  have haReg (i : Fin 43) (hi : i.val < 29) : a.regs i = x.regs i := by
    have hne (j : Fin 43) (hj : 29 ≤ j.val) : i ≠ j := fun he => by
      have := congrArg Fin.val he
      omega
    exact har i (hne orbitLast (by decide)) (hne lastOffset (by decide))
  obtain ⟨b, hb, hbc, hbm, hbr⟩ := score_exec a hm hletters ((haReg _ (by decide)).trans hr.hSide)
    ((haReg _ (by decide)).trans hr.hStage) ((haReg _ (by decide)).trans hr.hFirst)
    ((haReg _ (by decide)).trans hr.hColumn) ((haReg _ (by decide)).trans hr.hRank)
    ((haReg _ (by decide)).trans hr.cLetters) ((haReg _ (by decide)).trans hr.hCache) hs.cache
  have hbReg (i : Fin 43) (hi : i.val < 29) : b.regs i = x.regs i :=
    (hbr i (fun he => by subst i; change 30 < 29 at hi; omega)).trans (haReg i hi)
  obtain ⟨y, hy, hterm, hsel, hym, hyr⟩ := trial_exec b ((hbReg _ (by decide)).trans hr.hTerm)
    ((hbReg _ (by decide)).trans hr.hSelector) ((hbReg _ (by decide)).trans hr.hTerms)
    ((hbReg _ (by decide)).trans hr.hCandidate) ((hbReg _ (by decide)).trans hr.hOffset)
    ((hbReg _ (by decide)).trans hr.c4) ((hbReg _ (by decide)).trans hr.c2) hs.term hs.selector
  refine ⟨y, ha.seq (hb.seq hy), ?_, ?_, hterm, hsel, hym.trans (hbm.trans ham), ?_⟩
  · exact (hyr _ (by decide) (by decide) (by decide)).trans ((hbr _ (by decide)).trans hao)
  · exact (hyr _ (by decide) (by decide) (by decide)).trans hbc
  · intro i hi
    have hne (j : Fin 43) (hj : 29 ≤ j.val) : i ≠ j := fun he => by
      have := congrArg Fin.val he
      omega
    exact (hyr i (hne trialIndex (by decide)) (hne termAddr (by decide)) (hne selectorAddr (by decide))).trans
      (hbReg i hi)

private theorem order_exec {w : ℕ} (p : Parameters) (x : Data 43)
    (hd : x.regs depth = p.depth) (hc : x.regs column = p.column)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) :
    ExecWithin w orderCode x (x.set beforeColumn (decide (p.depth < p.column)).toNat) 3 := by
  have htest : (Cond.lt depth column).Holds x ↔ p.depth < p.column := by simp [Cond.holds_lt, hd, hc]
  by_cases h : p.depth < p.column
  · have he : ExecWithin w (ram[beforeColumn ← one] : Code .standard 43) x (x.set beforeColumn 1) 1 := by
      simpa only [h1] using (ExecWithin.copy (B := .standard) (w := w) (x := x) (d := beforeColumn) (s := one))
    simp only [h, decide_true, Bool.toNat_true]
    exact (ExecWithin.branch_pos (htest.mpr h) he).mono (by decide)
  · have he : ExecWithin w (ram[beforeColumn ← zero] : Code .standard 43) x (x.set beforeColumn 0) 1 := by
      rw [← h0]
      exact ExecWithin.copy
    simp only [h, decide_false, Bool.toNat_false]
    exact ExecWithin.branch_neg (mt htest.mp h) he

private theorem choice_exec {w : ℕ} (p : Parameters) (x : Data 43)
    (hd : x.regs depth = p.depth) (hc : x.regs column = p.column) (hi : x.regs candidate = p.candidate)
    (hf : x.regs fixedBase = p.origin + 4 * p.m) (hr : x.regs rankBase = p.origin + 3 * p.m)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (hspace : Fits w p.choice) :
    ExecWithin w choiceCode x
      ((x.set choiceAddr p.choice).set isRow (decide (p.column ≠ p.depth)).toNat) 4 := by
  have htest : (Cond.eq depth column).Holds x ↔ p.column = p.depth := by
    simp [Cond.holds_eq, hd, hc, eq_comm]
  by_cases h : p.column = p.depth
  · let v := p.origin + 4 * p.m + p.candidate
    let t := (x.set choiceAddr v).set isRow 0
    have hv : p.choice = v := ite_eq_left h
    have hf' : Fits w v := hv ▸ hspace
    have he : ExecWithin w (ram[choiceAddr ← fixedBase + candidate; isRow ← zero]) x t 2 := by
      ram_eval [t, v, hf, hi, h0, hf']
    simp only [hv, ne_eq, h, not_true_eq_false, decide_false, Bool.toNat_false]
    exact (ExecWithin.branch_pos (htest.mpr h) he).mono (by decide)
  · let v := p.origin + 3 * p.m + p.column
    let t := (x.set choiceAddr v).set isRow 1
    have hv : p.choice = v := ite_eq_right h
    have hf' : Fits w v := hv ▸ hspace
    have he : ExecWithin w (ram[choiceAddr ← rankBase + column; isRow ← one]) x t 2 := by
      ram_eval [t, v, hr, hc, h1, hf']
    simp only [hv, ne_eq, h, not_false_eq_true, decide_true, Bool.toNat_true]
    exact ExecWithin.branch_neg (mt htest.mp h) he

/-- Produce the exact selector record in a bounded number of instructions. -/
theorem exec {w out : ℕ} (p : Parameters) (x : Data 43) (hr : Registers x p) (hs : Space w p)
    (hm : 0 < p.m) (ho : x.regs dest = out) (hfit : Fits w (out + 25)) :
    ∃ y, ExecWithin w code x y 77 ∧ y.regs dest = out + 25 ∧ Block.HoldsList out p.words y.mem ∧
      (∀ a, a < out ∨ out + 25 ≤ a → y.mem a = x.mem a) ∧
      ∀ i : Fin 43, 0 < i.val → i.val < 29 → y.regs i = x.regs i := by
  obtain ⟨a, ha, hao, hac, hat, has, ham, har⟩ := address_exec p x hr hs hm
  let b := a.set beforeColumn (decide (p.depth < p.column)).toNat
  let c := (b.set choiceAddr p.choice).set isRow (decide (p.column ≠ p.depth)).toNat
  have hb : ExecWithin w orderCode a b 3 :=
    order_exec p a ((har depth (by decide)).trans hr.hDepth) ((har column (by decide)).trans hr.hColumn)
      ((har zero (by decide)).trans hr.c0) ((har one (by decide)).trans hr.c1)
  have hbr (i : Fin 43) (hi : i.val < 29) : b.regs i = x.regs i := by
    have hne : i ≠ beforeColumn := fun he => by subst i; change 34 < 29 at hi; omega
    exact (Data.set_regs_of_ne hne _).trans (har i hi)
  have hc : ExecWithin w choiceCode b c 4 := choice_exec p b
    ((hbr depth (by decide)).trans hr.hDepth) ((hbr column (by decide)).trans hr.hColumn)
    ((hbr candidate (by decide)).trans hr.hCandidate) ((hbr fixedBase (by decide)).trans hr.hFixed)
    ((hbr rankBase (by decide)).trans hr.hRankBase) ((hbr zero (by decide)).trans hr.c0)
    ((hbr one (by decide)).trans hr.c1) hs.choice
  have hcr (i : Fin 43) (hi : i.val < 29) : c.regs i = x.regs i := by
    have hne (j : Fin 43) (hj : 29 ≤ j.val) : i ≠ j := fun he => by
      have := congrArg Fin.val he
      omega
    simp only [c, Data.set_regs_of_ne (hne choiceAddr (by decide)), Data.set_regs_of_ne (hne isRow (by decide))]
    exact hbr i hi
  have ht : (Fin.ofNat 61 p.stage.val) = p.stage := Fin.ext (Nat.mod_eq_of_lt p.stage.isLt)
  have hzero := (hcr zero (by decide)).trans hr.c0
  have hone := (hcr one (by decide)).trans hr.c1
  have htwo := (hcr two (by decide)).trans hr.c2
  have hsix := (hcr six (by decide)).trans hr.c6
  have hcolors := (hcr colors (by decide)).trans hr.c24
  have habc := (hcr alphabet (by decide)).trans hr.cLetters
  have horbits := (hcr orbits (by decide)).trans hr.cOrbit
  have hon := (hcr onWord (by decide)).trans hr.cOn
  have hoff := (hcr offWord (by decide)).trans hr.cOff
  have hroute := (hcr routes (by decide)).trans hr.hRoutes
  have hcol := (hcr columnRank (by decide)).trans hr.hRank
  have hcand := (hcr candidate (by decide)).trans hr.hCandidate
  have hscore := (hcr score (by decide)).trans hr.hScore
  have hstage := (hcr stage (by decide)).trans hr.hStage
  have hunset := (hcr unsetWord (by decide)).trans hr.hUnset
  have hOrbit : c.regs orbitLast = p.orbitEnd := by simpa +decide [c, b] using hao
  have hCache : c.regs cacheAddr = p.cache := by simpa +decide [c, b] using hac
  have hTerm : c.regs termAddr = p.termBase + 4 * p.trial := by simpa +decide [c, b] using hat
  have hSelect : c.regs selectorAddr = p.selectorBase + 2 * p.trial := by simpa +decide [c, b] using has
  have hOrder : c.regs beforeColumn = (decide (p.depth < p.column)).toNat := by simp +decide [c, b]
  have hChoice : c.regs choiceAddr = p.choice := by simp +decide [c]
  have hRow : c.regs isRow = (decide (p.column ≠ p.depth)).toNat := by simp [c]
  have hvalues : fields.map c.regs = p.words := by
    simp only [fields, List.map_cons, List.map_nil, hzero, hone, htwo, hsix, hcolors, habc, horbits, hon,
      hoff, hroute, hcol, hcand, hscore, hstage, hunset, hOrbit, hCache, hTerm, hSelect, hOrder, hChoice,
      hRow, Parameters.words, Parameters.orbitEnd, Parameters.cache, Parameters.choice,
      Parameters.termBase, Parameters.selectorBase, Parameters.trial, selectorWords, DepthSelection.termBase,
      DepthSelection.selectorBase, ht, Nat.add_assoc, Nat.mul_add, Nat.mul_assoc]
  obtain ⟨y, hy, hyd, hmem, hframe, hyreg⟩ := RAMDescriptorWriter.store_exec dest one c fields
    ((hcr dest (by decide)).trans ho) ((hcr one (by decide)).trans hr.c1) (by decide) (by decide) hfit
  refine ⟨y, ha.seq (hb.seq (hc.seq hy)), hyd, hvalues ▸ hmem, ?_, ?_⟩
  · have hcm : c.mem = x.mem := ham
    simpa only [hcm, show fields.length = 25 from rfl] using hframe
  · intro i hpos hi
    have hne : i ≠ dest := fun he => by subst i; change 0 < 0 at hpos; omega
    exact (hyreg i hne).trans (hcr i hi)

/-- The fixed score factors and per-depth capacity of a selector. -/
structure Config where
  capacity : ℕ → ℕ
  onValue : ℕ
  offValue : ℕ
  unsetValue : Fin 61 → ℕ

def Parameters.termBaseFor (p : Parameters) (cfg : Config) : ℕ :=
  selectorStart p.origin p.m + p.m * (2 * cfg.capacity p.m) + p.depth * (4 * cfg.capacity p.m)

def Parameters.selectorBaseFor (p : Parameters) (cfg : Config) : ℕ :=
  selectorStart p.origin p.m + p.depth * (2 * cfg.capacity p.m)

def Parameters.wordsFor (p : Parameters) (cfg : Config) : List ℕ :=
  [0, 24, p.orbitEnd, 1, 6, 0, (decide (p.depth < p.column)).toNat, p.columnRank, p.candidate,
    letters, 6 ^ 24, p.table, p.termBaseFor cfg + 4 * p.trial, p.selectorBaseFor cfg + 2 * p.trial,
    p.cache, p.choice, p.columnRank, (decide (p.column ≠ p.depth)).toNat, p.score,
    p.stage.val, cfg.unsetValue p.stage, cfg.onValue, cfg.offValue, 1, 2]

structure RegistersFor (cfg : Config) (x : Data 43) (p : Parameters) : Prop where
  c0 : x.regs zero = 0
  c1 : x.regs one = 1
  c2 : x.regs two = 2
  c4 : x.regs four = 4
  c6 : x.regs six = 6
  c24 : x.regs colors = 24
  cLetters : x.regs alphabet = letters
  cOrbit : x.regs orbits = 6 ^ 24
  cOn : x.regs onWord = cfg.onValue
  cOff : x.regs offWord = cfg.offValue
  hSide : x.regs side = p.m
  hRaw : x.regs raw = p.raw
  hRoutes : x.regs routes = p.table
  hDepth : x.regs depth = p.depth
  hCandidate : x.regs candidate = p.candidate
  hTerms : x.regs terms = p.terms
  hOffset : x.regs offset = p.offset
  hStage : x.regs stage = p.stage.val
  hFirst : x.regs first = p.first
  hColumn : x.regs column = p.column
  hRank : x.regs columnRank = p.columnRank
  hScore : x.regs score = p.score
  hUnset : x.regs unsetWord = cfg.unsetValue p.stage
  hCache : x.regs cacheBase = cacheStart p.origin p.m
  hTerm : x.regs termBase = p.termBaseFor cfg
  hSelector : x.regs selectorBase = p.selectorBaseFor cfg
  hRankBase : x.regs rankBase = p.origin + 3 * p.m
  hFixed : x.regs fixedBase = p.origin + 4 * p.m

structure SpaceFor (cfg : Config) (w : ℕ) (p : Parameters) : Prop where
  raw : Fits w p.orbitEnd
  cache : Fits w p.cache
  term : Fits w (p.termBaseFor cfg + 4 * p.trial)
  selector : Fits w (p.selectorBaseFor cfg + 2 * p.trial)
  choice : Fits w p.choice

private theorem orbit_execFor (cfg : Config) {w : ℕ} (p : Parameters) (x : Data 43) (hr : RegistersFor cfg x p)
    (hs : Fits w p.orbitEnd) :
    ∃ y, ExecWithin w orbitAddress x y 6 ∧ y.regs orbitLast = p.orbitEnd ∧ y.mem = x.mem ∧
      ∀ i : Fin 43, i ≠ orbitLast → i ≠ lastOffset → y.regs i = x.regs i := by
  let o := p.column * p.m + p.depth
  have h₁ : Fits w (p.column * p.m) := hs.of_le (by unfold Parameters.orbitEnd; omega)
  have h₂ : Fits w o := hs.of_le (by unfold Parameters.orbitEnd; dsimp [o]; omega)
  have h₃ : Fits w (o * 24) := hs.of_le (by unfold Parameters.orbitEnd; dsimp [o]; omega)
  have h₄ : Fits w (o * 24 + p.raw) := hs.of_le (by unfold Parameters.orbitEnd; dsimp [o]; omega)
  have h₅ : Fits w 23 := hs.of_le (by unfold Parameters.orbitEnd; omega)
  have h₆ : o * 24 + p.raw + 23 = p.orbitEnd := by unfold Parameters.orbitEnd o; ring
  let y := (x.set orbitLast (p.column * p.m)).set orbitLast o |>.set orbitLast (o * 24)
    |>.set orbitLast (o * 24 + p.raw) |>.set lastOffset 23 |>.set orbitLast p.orbitEnd
  have he : ExecWithin w orbitAddress x y 6 := by
    unfold orbitAddress
    ram_eval [y, o, hr.hColumn, hr.hSide, hr.hDepth, hr.c24, hr.hRaw, hr.c1,
      h₁, h₂, h₃, h₄, h₅, h₆, hs]
  exact ⟨y, he, by simp [y], rfl, fun i hi hj => by simp only [y, Data.set_regs_of_ne hi, Data.set_regs_of_ne hj]⟩

private theorem address_execFor (cfg : Config) {w : ℕ} (p : Parameters) (x : Data 43) (hr : RegistersFor cfg x p)
    (hs : SpaceFor cfg w p) (hm : 0 < p.m) :
    ∃ y, ExecWithin w addresses x y 19 ∧
      y.regs orbitLast = p.orbitEnd ∧ y.regs cacheAddr = p.cache ∧
      y.regs termAddr = p.termBaseFor cfg + 4 * p.trial ∧ y.regs selectorAddr = p.selectorBaseFor cfg + 2 * p.trial ∧
      y.mem = x.mem ∧ ∀ i : Fin 43, i.val < 29 → y.regs i = x.regs i := by
  obtain ⟨a, ha, hao, ham, har⟩ := orbit_execFor cfg p x hr hs.raw
  have hletters : 0 < letters := by rw [letters_eq]; exact Fintype.card_pos
  have haReg (i : Fin 43) (hi : i.val < 29) : a.regs i = x.regs i := by
    have hne (j : Fin 43) (hj : 29 ≤ j.val) : i ≠ j := fun he => by
      have := congrArg Fin.val he
      omega
    exact har i (hne orbitLast (by decide)) (hne lastOffset (by decide))
  obtain ⟨b, hb, hbc, hbm, hbr⟩ := score_exec a hm hletters ((haReg _ (by decide)).trans hr.hSide)
    ((haReg _ (by decide)).trans hr.hStage) ((haReg _ (by decide)).trans hr.hFirst)
    ((haReg _ (by decide)).trans hr.hColumn) ((haReg _ (by decide)).trans hr.hRank)
    ((haReg _ (by decide)).trans hr.cLetters) ((haReg _ (by decide)).trans hr.hCache) hs.cache
  have hbReg (i : Fin 43) (hi : i.val < 29) : b.regs i = x.regs i :=
    (hbr i (fun he => by subst i; change 30 < 29 at hi; omega)).trans (haReg i hi)
  obtain ⟨y, hy, hterm, hsel, hym, hyr⟩ := trial_exec b ((hbReg _ (by decide)).trans hr.hTerm)
    ((hbReg _ (by decide)).trans hr.hSelector) ((hbReg _ (by decide)).trans hr.hTerms)
    ((hbReg _ (by decide)).trans hr.hCandidate) ((hbReg _ (by decide)).trans hr.hOffset)
    ((hbReg _ (by decide)).trans hr.c4) ((hbReg _ (by decide)).trans hr.c2) hs.term hs.selector
  refine ⟨y, ha.seq (hb.seq hy), ?_, ?_, hterm, hsel, hym.trans (hbm.trans ham), ?_⟩
  · exact (hyr _ (by decide) (by decide) (by decide)).trans ((hbr _ (by decide)).trans hao)
  · exact (hyr _ (by decide) (by decide) (by decide)).trans hbc
  · intro i hi
    have hne (j : Fin 43) (hj : 29 ≤ j.val) : i ≠ j := fun he => by
      have := congrArg Fin.val he
      omega
    exact (hyr i (hne trialIndex (by decide)) (hne termAddr (by decide)) (hne selectorAddr (by decide))).trans
      (hbReg i hi)

/-- Produce the exact selector record in a bounded number of instructions. -/
theorem execFor (cfg : Config) {w out : ℕ} (p : Parameters) (x : Data 43) (hr : RegistersFor cfg x p) (hs : SpaceFor cfg w p)
    (hm : 0 < p.m) (ho : x.regs dest = out) (hfit : Fits w (out + 25)) :
    ∃ y, ExecWithin w code x y 77 ∧ y.regs dest = out + 25 ∧ Block.HoldsList out (p.wordsFor cfg) y.mem ∧
      (∀ a, a < out ∨ out + 25 ≤ a → y.mem a = x.mem a) ∧
      ∀ i : Fin 43, 0 < i.val → i.val < 29 → y.regs i = x.regs i := by
  obtain ⟨a, ha, hao, hac, hat, has, ham, har⟩ := address_execFor cfg p x hr hs hm
  let b := a.set beforeColumn (decide (p.depth < p.column)).toNat
  let c := (b.set choiceAddr p.choice).set isRow (decide (p.column ≠ p.depth)).toNat
  have hb : ExecWithin w orderCode a b 3 :=
    order_exec p a ((har depth (by decide)).trans hr.hDepth) ((har column (by decide)).trans hr.hColumn)
      ((har zero (by decide)).trans hr.c0) ((har one (by decide)).trans hr.c1)
  have hbr (i : Fin 43) (hi : i.val < 29) : b.regs i = x.regs i := by
    have hne : i ≠ beforeColumn := fun he => by subst i; change 34 < 29 at hi; omega
    exact (Data.set_regs_of_ne hne _).trans (har i hi)
  have hc : ExecWithin w choiceCode b c 4 := choice_exec p b
    ((hbr depth (by decide)).trans hr.hDepth) ((hbr column (by decide)).trans hr.hColumn)
    ((hbr candidate (by decide)).trans hr.hCandidate) ((hbr fixedBase (by decide)).trans hr.hFixed)
    ((hbr rankBase (by decide)).trans hr.hRankBase) ((hbr zero (by decide)).trans hr.c0)
    ((hbr one (by decide)).trans hr.c1) hs.choice
  have hcr (i : Fin 43) (hi : i.val < 29) : c.regs i = x.regs i := by
    have hne (j : Fin 43) (hj : 29 ≤ j.val) : i ≠ j := fun he => by
      have := congrArg Fin.val he
      omega
    simp only [c, Data.set_regs_of_ne (hne choiceAddr (by decide)), Data.set_regs_of_ne (hne isRow (by decide))]
    exact hbr i hi
  have hzero := (hcr zero (by decide)).trans hr.c0
  have hone := (hcr one (by decide)).trans hr.c1
  have htwo := (hcr two (by decide)).trans hr.c2
  have hsix := (hcr six (by decide)).trans hr.c6
  have hcolors := (hcr colors (by decide)).trans hr.c24
  have habc := (hcr alphabet (by decide)).trans hr.cLetters
  have horbits := (hcr orbits (by decide)).trans hr.cOrbit
  have hon := (hcr onWord (by decide)).trans hr.cOn
  have hoff := (hcr offWord (by decide)).trans hr.cOff
  have hroute := (hcr routes (by decide)).trans hr.hRoutes
  have hcol := (hcr columnRank (by decide)).trans hr.hRank
  have hcand := (hcr candidate (by decide)).trans hr.hCandidate
  have hscore := (hcr score (by decide)).trans hr.hScore
  have hstage := (hcr stage (by decide)).trans hr.hStage
  have hunset := (hcr unsetWord (by decide)).trans hr.hUnset
  have hOrbit : c.regs orbitLast = p.orbitEnd := by simpa +decide [c, b] using hao
  have hCache : c.regs cacheAddr = p.cache := by simpa +decide [c, b] using hac
  have hTerm : c.regs termAddr = p.termBaseFor cfg + 4 * p.trial := by simpa +decide [c, b] using hat
  have hSelect : c.regs selectorAddr = p.selectorBaseFor cfg + 2 * p.trial := by simpa +decide [c, b] using has
  have hOrder : c.regs beforeColumn = (decide (p.depth < p.column)).toNat := by simp +decide [c, b]
  have hChoice : c.regs choiceAddr = p.choice := by simp +decide [c]
  have hRow : c.regs isRow = (decide (p.column ≠ p.depth)).toNat := by simp [c]
  have hvalues : fields.map c.regs = p.wordsFor cfg := by
    simp only [fields, List.map_cons, List.map_nil, hzero, hone, htwo, hsix, hcolors, habc, horbits, hon,
      hoff, hroute, hcol, hcand, hscore, hstage, hunset, hOrbit, hCache, hTerm, hSelect, hOrder, hChoice,
      hRow, Parameters.wordsFor, Parameters.orbitEnd, Parameters.cache, Parameters.choice,
      Parameters.trial]
  obtain ⟨y, hy, hyd, hmem, hframe, hyreg⟩ := RAMDescriptorWriter.store_exec dest one c fields
    ((hcr dest (by decide)).trans ho) ((hcr one (by decide)).trans hr.c1) (by decide) (by decide) hfit
  refine ⟨y, ha.seq (hb.seq (hc.seq hy)), hyd, hvalues ▸ hmem, ?_, ?_⟩
  · have hcm : c.mem = x.mem := ham
    simpa only [hcm, show fields.length = 25 from rfl] using hframe
  · intro i hpos hi
    have hne : i ≠ dest := fun he => by subst i; change 0 < 0 at hpos; omega
    exact (hyreg i hne).trans (hcr i hi)

end Rubik.Cube.Slotnet61.SelectorHeaderWriter
