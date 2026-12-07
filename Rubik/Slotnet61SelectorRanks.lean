module

public import Rubik.Slotnet61SelectorWriterSpace
public import Rubik.RAMDescriptorCost
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Emit the trials for one incidence and one candidate in column-rank order. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.SelectorRanks

open Cslib.WordRAM IntegerScores SelectorHeaderWriter

abbrev bank (i : Fin 43) : Fin 47 := Fin.castAdd 4 i
abbrev cursor : Fin 47 := 43
abbrev stop : Fin 47 := 44
abbrev table : Fin 47 := 45
abbrev addr : Fin 47 := 46

abbrev out := bank dest
abbrev off := bank offset
abbrev c1 := bank one
abbrev r := bank columnRank

def loadRank : Code .standard 47 := ram[addr ← table + cursor; r ← *addr]
def advance : Code .standard 47 := ram[off ← off + c1; cursor ← cursor + c1]
def step : Code .standard 47 := .seq loadRank (.seq (SelectorHeaderWriter.code.rename bank) advance)
def code : Code .standard 47 := .loop (.lt cursor stop) step

def update (p : Parameters) (j rank : ℕ) : Parameters :=
  { p with offset := p.offset + j, columnRank := rank }

def word (p : Parameters) (j : ℕ) (rank : Fin letters) : List ℕ := (update p j rank.val).words

theorem word_length (p : Parameters) (j : ℕ) (rank : Fin letters) : (word p j rank).length = 25 := rfl

private theorem Registers.congr {x y : Data 43} {p q : Parameters} (h : Registers x p)
    (hq : q = {p with offset := q.offset, columnRank := q.columnRank})
    (hoff : y.regs offset = q.offset) (hr : y.regs columnRank = q.columnRank)
    (hf : ∀ i : Fin 43, 0 < i.val → i.val < 29 → i ≠ offset → i ≠ columnRank → y.regs i = x.regs i) :
    Registers y q := by
  have he : ∀ i : Fin 43, 0 < i.val → i.val < 29 → i ≠ offset → i ≠ columnRank →
      y.regs i = x.regs i := hf
  constructor
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.c0
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.c1
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.c2
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.c4
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.c6
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.c24
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.cLetters
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.cOrbit
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.cOn
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.cOff
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hSide
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hRaw
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hRoutes
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hDepth
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hCandidate
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hTerms
  · exact hoff
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hStage
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hFirst
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hColumn
  · exact hr
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hScore
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hUnset
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hCache
  · have ha : q.termBase = p.termBase := by rw [hq]; rfl
    rw [ha]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hTerm
  · have ha : q.selectorBase = p.selectorBase := by rw [hq]; rfl
    rw [ha]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hSelector
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hRankBase
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hFixed

private theorem load_exec {w base k rank : ℕ} (x : Data 47) (hb : x.regs table = base)
    (hk : x.regs cursor = k) (hf : Fits w (base + k)) (hr : x.mem (base + k) = rank) :
    ExecWithin w loadRank x ((x.set addr (base + k)).set r rank) 2 := by
  ram_eval [loadRank, hb, hk, hf, hr]

set_option maxHeartbeats 900000 in
private theorem step_exec {w base k : ℕ} (p : Parameters) (c : Fin letters) (x : Data 47)
    (h : Registers (x.comap bank) p) (hb : x.regs table = base) (hk : x.regs cursor = k)
    (ha : Fits w (base + k)) (hr : x.mem (base + k) = c.val)
    (hs : Space w (update p 0 c.val)) (hm : 0 < p.m)
    (hout : Fits w (x.regs out + 25)) (hoff : Fits w (p.offset + 1)) (hnext : Fits w (k + 1)) :
    ∃ y, ExecWithin w step x y 81 ∧
      Registers (y.comap bank) (update p 1 c.val) ∧
      y.regs cursor = k + 1 ∧ y.regs stop = x.regs stop ∧ y.regs table = base ∧
      y.regs out = x.regs out + 25 ∧ Block.HoldsList (x.regs out) (word p 0 c) y.mem ∧
      ∀ a, a < x.regs out ∨ x.regs out + 25 ≤ a → y.mem a = x.mem a := by
  let q := update p 0 c.val
  let a := (x.set addr (base + k)).set r c.val
  have hea : ExecWithin w loadRank x a 2 := load_exec x hb hk ha hr
  have hpre (i : Fin 47) (h₁ : i ≠ addr) (h₂ : i ≠ r) : a.regs i = x.regs i :=
    (Data.set_regs_of_ne h₂ _).trans (Data.set_regs_of_ne h₁ _)
  have hpre' (i : Fin 43) (hi : i ≠ columnRank) :
      (a.comap bank).regs i = (x.comap bank).regs i := by
    exact hpre (bank i) (fun he => by
      have hval := congrArg Fin.val he
      change i.val = 46 at hval
      have := i.isLt
      omega) (fun he => hi ((Fin.castAdd_injective 43 4) he))
  have hlo : a.regs out = x.regs out := hpre _ (by decide) (by decide)
  have har : a.regs r = c.val := Data.set_regs_self ..
  have hq : Registers (a.comap bank) q := Registers.congr h rfl
    ((hpre' offset (by decide)).trans (h.hOffset.trans (Nat.add_zero _).symm))
    har (fun i _ _ _ hi => hpre' i hi)
  obtain ⟨z, hz, ⟨hzd, hzm, hzf, hzreg⟩, hframe⟩ := ExecWithin.rename_post (Fin.castAdd_injective 43 4)
    (SelectorHeaderWriter.exec q (a.comap bank) hq hs hm hlo hout)
  let y := (z.set off (p.offset + 1)).set cursor (k + 1)
  have hctrl (i : Fin 47) (hi : 43 ≤ i.val) : z.regs i = a.regs i :=
    hframe i (fun k he => by
      have hval := congrArg Fin.val he
      change k.val = i.val at hval
      have := k.isLt
      omega)
  have hzer : (z.comap bank).regs offset = p.offset :=
    (hzreg offset (by decide) (by decide)).trans ((hpre' offset (by decide)).trans h.hOffset)
  have hzone : z.regs c1 = 1 :=
    (hzreg one (by decide) (by decide)).trans ((hpre' one (by decide)).trans h.c1)
  have hzi : z.regs cursor = k :=
    (hctrl cursor (by decide)).trans ((hpre _ (by decide) (by decide)).trans hk)
  have hza : ExecWithin w advance z y 2 := by
    change z.regs off = p.offset at hzer
    ram_eval [advance, y, hzer, hzone, hzi, hoff, hnext]
  have hpost (i : Fin 47) (hi : i ≠ cursor) (hi' : i ≠ off) :
      y.regs i = z.regs i := (Data.set_regs_of_ne hi _).trans (Data.set_regs_of_ne hi' _)
  have hyq : Registers (y.comap bank) (update p 1 c.val) := by
    apply Registers.congr h rfl
    · change y.regs off = p.offset + 1
      exact (Data.set_regs_of_ne (by decide) _).trans (Data.set_regs_self ..)
    · change y.regs r = c.val
      exact (hpost _ (by decide) (by decide)).trans ((hzreg columnRank (by decide) (by decide)).trans har)
    · intro i h₁ h₂ hi₁ hi₂
      exact (hpost (bank i) (fun he => by have hv := congrArg Fin.val he; change i.val = 43 at hv; omega)
        (fun he => hi₁ ((Fin.castAdd_injective 43 4) he))).trans
        ((hzreg i h₁ h₂).trans (hpre' i hi₂))
  have hglobals (i : Fin 47) (hi : 43 ≤ i.val) (h₁ : i ≠ cursor) (h₂ : i ≠ off)
      (h₃ : i ≠ addr) (h₄ : i ≠ r) : y.regs i = x.regs i :=
    (hpost i h₁ h₂).trans ((hctrl i hi).trans (hpre i h₃ h₄))
  refine ⟨y, hea.seq (hz.seq hza), hyq, Data.set_regs_self ..,
    hglobals stop (by decide) (by decide) (by decide) (by decide) (by decide),
    (hglobals table (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb,
    (hpost out (by decide) (by decide)).trans hzd, hzm, ?_⟩
  intro i hi
  exact hzf i hi

def records (p : Parameters) (ranks : List (Fin letters)) : List ℕ :=
  ranks.zipIdx.flatMap fun a => word p a.2 a.1

theorem records_length (p : Parameters) (ranks : List (Fin letters)) :
    (records p ranks).length = 25 * ranks.length := by
  unfold records
  rw [RAMDescriptorWriter.records_length (s := 25) ranks.zipIdx (fun a => word p a.2 a.1) (fun _ => rfl),
    List.length_zipIdx, Nat.mul_comm]

set_option maxHeartbeats 1300000 in
/-- Replay the fixed column-rank table for this incidence. The loop appends
25 words per trial and advances the offset within the candidate's block. -/
theorem exec {w base outBase : ℕ} (p : Parameters) (ranks : List (Fin letters)) (x : Data 47)
    (hr : Registers (x.comap bank) p) (hinit : x.regs cursor = 0)
    (hstop : x.regs stop = ranks.length) (hb : x.regs table = base) (ho : x.regs out = outBase)
    (hm : 0 < p.m) (hgap : base + ranks.length ≤ outBase)
    (hf : Fits w (outBase + 25 * ranks.length)) (hoff : Fits w (p.offset + ranks.length))
    (hspace : ∀ k : Fin ranks.length, Space w (update p k.val (ranks.get k).val))
    (hdata : Block.HoldsList base (ranks.map Fin.val) x.mem) :
    ∃ y, ExecWithin w code x y (83 * ranks.length + 2) ∧
      Registers (y.comap bank) (update p ranks.length (y.regs r)) ∧
      y.regs stop = ranks.length ∧ y.regs table = base ∧
      y.regs out = outBase + (records p ranks).length ∧ Block.HoldsList outBase (records p ranks) y.mem ∧
      ∀ a, a < outBase ∨ outBase + (records p ranks).length ≤ a → y.mem a = x.mem a := by
  let n := ranks.length
  let v (k : ℕ) := ((ranks[k]?).map Fin.val).getD 0
  let row (k : ℕ) := (update p k (v k)).words
  let R (y : Data 47) := Registers (y.comap bank) (update p (y.regs cursor) (y.regs r)) ∧
    y.regs stop = n ∧ y.regs table = base ∧ Block.HoldsList base (ranks.map Fin.val) y.mem
  have hp : ∀ j, ((List.range j).flatMap row).length = 25 * j := by
    intro j
    rw [RAMDescriptorWriter.records_length (s := 25) _ row (fun _ => rfl), List.length_range, Nat.mul_comm]
  have hx : R x := by
    have he : update p (x.regs cursor) (x.regs r) = p := by
      have h : x.regs r = p.columnRank := hr.hRank
      rw [hinit, h]
      cases p
      simp [update]
    exact ⟨he.symm ▸ hr, hstop, hb, hdata⟩
  have hstep (y : Data 47) (hy : R y) (hk : y.regs cursor < n)
      (hp' : y.regs out = outBase + ((List.range (y.regs cursor)).flatMap row).length) :
      let k := y.regs cursor
      let start := y.regs out
      ∃ z, ExecWithin w step y z 81 ∧ R z ∧ z.regs cursor = k + 1 ∧
        z.regs out = start + (row k).length ∧ Block.HoldsList start (row k) z.mem ∧
        ∀ a, a < start ∨ start + (row k).length ≤ a → z.mem a = y.mem a := by
    let k := y.regs cursor
    change k < ranks.length at hk
    let c := ranks[k]
    let q := update p k (y.regs r)
    have he : v k = c.val := by simp only [v, c, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
    have hread : y.mem (base + k) = c.val := by
      have h := hy.2.2.2.get k (by rwa [List.length_map])
      simpa only [c, List.getElem_map] using h
    have haddr : Fits w (base + k) := hf.of_le (by omega)
    have hnext : Fits w (k + 1) := hf.of_le (by omega)
    have hcap : Fits w (y.regs out + 25) := hf.of_le (by rw [hp', hp]; change k < ranks.length at hk; omega)
    have hoff' : Fits w (q.offset + 1) := hoff.of_le (show p.offset + k + 1 ≤ p.offset + ranks.length by omega)
    have hq : update q 0 c.val = update p k c.val := by simp [q, update]
    have hq' : update q 1 c.val = update p (k + 1) c.val := by simp [q, update, Nat.add_assoc]
    have hs : Space w (update q 0 c.val) := hq.symm ▸ hspace ⟨k, hk⟩
    obtain ⟨z, hz, hzr, hzi, hzs, hzt, hzo, hzw, hzf⟩ := step_exec q c y hy.1 hy.2.2.1 rfl haddr
      hread hs hm hcap hoff' hnext
    have hrank : z.regs r = c.val := hzr.hRank
    have hnew : update p (z.regs cursor) (z.regs r) = update q 1 c.val := by rw [hzi, hrank, hq']
    have hm : Block.HoldsList base (ranks.map Fin.val) z.mem := by
      apply hy.2.2.2.frame
      intro a hlo hhi
      apply hzf a
      left
      rw [List.length_map] at hhi
      rw [hp']
      omega
    have hwords : row k = word q 0 c := by
      change (update p k (v k)).words = (update q 0 c.val).words
      rw [he, hq]
    refine ⟨z, hz, ⟨hnew.symm ▸ hzr, hzs.trans hy.2.1, hzt, hm⟩, hzi, hzo, ?_, hzf⟩
    change Block.HoldsList (y.regs out) (row k) z.mem
    rwa [hwords]
  obtain ⟨y, hy, hR, hyi, hyd, hym, hyf⟩ := RAMDescriptorWriter.stream_exec_cost cursor stop out step
    row R (fun _ => 81) (fun k => 83 * (n - k)) x hx hinit ho (fun _ h => h.2.1) (by
      intro k hk
      omega) hstep
  have he : (List.range n).flatMap row = records p ranks := by
    unfold records
    simp only [List.flatMap_def]
    congr 1
    apply List.ext_getElem
    · simp [n]
    · intro i hi hi'
      have h : i < ranks.length := by simpa only [List.length_map, List.length_range, n] using hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.zero_add,
        row, v, word, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
  rw [he] at hyd hym hyf
  have hyR := hR.1
  rw [hyi] at hyR
  exact ⟨y, by simpa only [code, Nat.sub_zero, n] using hy, hyR, hR.2.1, hR.2.2.1, hyd, hym, hyf⟩

def wordFor (cfg : Config) (p : Parameters) (j : ℕ) (rank : Fin letters) : List ℕ := (update p j rank.val).wordsFor cfg

theorem word_lengthFor (cfg : Config) (p : Parameters) (j : ℕ) (rank : Fin letters) : (wordFor cfg p j rank).length = 25 := rfl

private theorem RegistersFor.congr {cfg : Config} {x y : Data 43} {p q : Parameters} (h : RegistersFor cfg x p)
    (hq : q = {p with offset := q.offset, columnRank := q.columnRank})
    (hoff : y.regs offset = q.offset) (hr : y.regs columnRank = q.columnRank)
    (hf : ∀ i : Fin 43, 0 < i.val → i.val < 29 → i ≠ offset → i ≠ columnRank → y.regs i = x.regs i) :
    RegistersFor cfg y q := by
  have he : ∀ i : Fin 43, 0 < i.val → i.val < 29 → i ≠ offset → i ≠ columnRank →
      y.regs i = x.regs i := hf
  constructor
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.c0
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.c1
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.c2
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.c4
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.c6
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.c24
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.cLetters
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.cOrbit
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.cOn
  · exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.cOff
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hSide
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hRaw
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hRoutes
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hDepth
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hCandidate
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hTerms
  · exact hoff
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hStage
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hFirst
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hColumn
  · exact hr
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hScore
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hUnset
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hCache
  · have ha : q.termBaseFor cfg = p.termBaseFor cfg := by rw [hq]; rfl
    rw [ha]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hTerm
  · have ha : q.selectorBaseFor cfg = p.selectorBaseFor cfg := by rw [hq]; rfl
    rw [ha]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hSelector
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hRankBase
  · rw [hq]
    exact (he _ (by decide) (by decide) (by decide) (by decide)).trans h.hFixed

set_option maxHeartbeats 900000 in
private theorem step_execFor (cfg : Config) {w base k : ℕ} (p : Parameters) (c : Fin letters) (x : Data 47)
    (h : RegistersFor cfg (x.comap bank) p) (hb : x.regs table = base) (hk : x.regs cursor = k)
    (ha : Fits w (base + k)) (hr : x.mem (base + k) = c.val)
    (hs : SpaceFor cfg w (update p 0 c.val)) (hm : 0 < p.m)
    (hout : Fits w (x.regs out + 25)) (hoff : Fits w (p.offset + 1)) (hnext : Fits w (k + 1)) :
    ∃ y, ExecWithin w step x y 81 ∧
      RegistersFor cfg (y.comap bank) (update p 1 c.val) ∧
      y.regs cursor = k + 1 ∧ y.regs stop = x.regs stop ∧ y.regs table = base ∧
      y.regs out = x.regs out + 25 ∧ Block.HoldsList (x.regs out) (wordFor cfg p 0 c) y.mem ∧
      ∀ a, a < x.regs out ∨ x.regs out + 25 ≤ a → y.mem a = x.mem a := by
  let q := update p 0 c.val
  let a := (x.set addr (base + k)).set r c.val
  have hea : ExecWithin w loadRank x a 2 := load_exec x hb hk ha hr
  have hpre (i : Fin 47) (h₁ : i ≠ addr) (h₂ : i ≠ r) : a.regs i = x.regs i :=
    (Data.set_regs_of_ne h₂ _).trans (Data.set_regs_of_ne h₁ _)
  have hpre' (i : Fin 43) (hi : i ≠ columnRank) :
      (a.comap bank).regs i = (x.comap bank).regs i := by
    exact hpre (bank i) (fun he => by
      have hval := congrArg Fin.val he
      change i.val = 46 at hval
      have := i.isLt
      omega) (fun he => hi ((Fin.castAdd_injective 43 4) he))
  have hlo : a.regs out = x.regs out := hpre _ (by decide) (by decide)
  have har : a.regs r = c.val := Data.set_regs_self ..
  have hq : RegistersFor cfg (a.comap bank) q := RegistersFor.congr h rfl
    ((hpre' offset (by decide)).trans (h.hOffset.trans (Nat.add_zero _).symm))
    har (fun i _ _ _ hi => hpre' i hi)
  obtain ⟨z, hz, ⟨hzd, hzm, hzf, hzreg⟩, hframe⟩ := ExecWithin.rename_post (Fin.castAdd_injective 43 4)
    (SelectorHeaderWriter.execFor cfg q (a.comap bank) hq hs hm hlo hout)
  let y := (z.set off (p.offset + 1)).set cursor (k + 1)
  have hctrl (i : Fin 47) (hi : 43 ≤ i.val) : z.regs i = a.regs i :=
    hframe i (fun k he => by
      have hval := congrArg Fin.val he
      change k.val = i.val at hval
      have := k.isLt
      omega)
  have hzer : (z.comap bank).regs offset = p.offset :=
    (hzreg offset (by decide) (by decide)).trans ((hpre' offset (by decide)).trans h.hOffset)
  have hzone : z.regs c1 = 1 :=
    (hzreg one (by decide) (by decide)).trans ((hpre' one (by decide)).trans h.c1)
  have hzi : z.regs cursor = k :=
    (hctrl cursor (by decide)).trans ((hpre _ (by decide) (by decide)).trans hk)
  have hza : ExecWithin w advance z y 2 := by
    change z.regs off = p.offset at hzer
    ram_eval [advance, y, hzer, hzone, hzi, hoff, hnext]
  have hpost (i : Fin 47) (hi : i ≠ cursor) (hi' : i ≠ off) :
      y.regs i = z.regs i := (Data.set_regs_of_ne hi _).trans (Data.set_regs_of_ne hi' _)
  have hyq : RegistersFor cfg (y.comap bank) (update p 1 c.val) := by
    apply RegistersFor.congr h rfl
    · change y.regs off = p.offset + 1
      exact (Data.set_regs_of_ne (by decide) _).trans (Data.set_regs_self ..)
    · change y.regs r = c.val
      exact (hpost _ (by decide) (by decide)).trans ((hzreg columnRank (by decide) (by decide)).trans har)
    · intro i h₁ h₂ hi₁ hi₂
      exact (hpost (bank i) (fun he => by have hv := congrArg Fin.val he; change i.val = 43 at hv; omega)
        (fun he => hi₁ ((Fin.castAdd_injective 43 4) he))).trans
        ((hzreg i h₁ h₂).trans (hpre' i hi₂))
  have hglobals (i : Fin 47) (hi : 43 ≤ i.val) (h₁ : i ≠ cursor) (h₂ : i ≠ off)
      (h₃ : i ≠ addr) (h₄ : i ≠ r) : y.regs i = x.regs i :=
    (hpost i h₁ h₂).trans ((hctrl i hi).trans (hpre i h₃ h₄))
  refine ⟨y, hea.seq (hz.seq hza), hyq, Data.set_regs_self ..,
    hglobals stop (by decide) (by decide) (by decide) (by decide) (by decide),
    (hglobals table (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb,
    (hpost out (by decide) (by decide)).trans hzd, hzm, ?_⟩
  intro i hi
  exact hzf i hi

def recordsFor (cfg : Config) (p : Parameters) (ranks : List (Fin letters)) : List ℕ :=
  ranks.zipIdx.flatMap fun a => wordFor cfg p a.2 a.1

theorem records_lengthFor (cfg : Config) (p : Parameters) (ranks : List (Fin letters)) :
    (recordsFor cfg p ranks).length = 25 * ranks.length := by
  unfold recordsFor
  rw [RAMDescriptorWriter.records_length (s := 25) ranks.zipIdx (fun a => wordFor cfg p a.2 a.1) (fun _ => rfl),
    List.length_zipIdx, Nat.mul_comm]

set_option maxHeartbeats 1300000 in
/-- Replay the fixed column-rank table for this incidence. The loop appends
25 words per trial and advances the offset within the candidate's block. -/
theorem execFor (cfg : Config) {w base outBase : ℕ} (p : Parameters) (ranks : List (Fin letters)) (x : Data 47)
    (hr : RegistersFor cfg (x.comap bank) p) (hinit : x.regs cursor = 0)
    (hstop : x.regs stop = ranks.length) (hb : x.regs table = base) (ho : x.regs out = outBase)
    (hm : 0 < p.m) (hgap : base + ranks.length ≤ outBase)
    (hf : Fits w (outBase + 25 * ranks.length)) (hoff : Fits w (p.offset + ranks.length))
    (hspace : ∀ k : Fin ranks.length, SpaceFor cfg w (update p k.val (ranks.get k).val))
    (hdata : Block.HoldsList base (ranks.map Fin.val) x.mem) :
    ∃ y, ExecWithin w code x y (83 * ranks.length + 2) ∧
      RegistersFor cfg (y.comap bank) (update p ranks.length (y.regs r)) ∧
      y.regs stop = ranks.length ∧ y.regs table = base ∧
      y.regs out = outBase + (recordsFor cfg p ranks).length ∧ Block.HoldsList outBase (recordsFor cfg p ranks) y.mem ∧
      ∀ a, a < outBase ∨ outBase + (recordsFor cfg p ranks).length ≤ a → y.mem a = x.mem a := by
  let n := ranks.length
  let v (k : ℕ) := ((ranks[k]?).map Fin.val).getD 0
  let row (k : ℕ) := (update p k (v k)).wordsFor cfg
  let R (y : Data 47) := RegistersFor cfg (y.comap bank) (update p (y.regs cursor) (y.regs r)) ∧
    y.regs stop = n ∧ y.regs table = base ∧ Block.HoldsList base (ranks.map Fin.val) y.mem
  have hp : ∀ j, ((List.range j).flatMap row).length = 25 * j := by
    intro j
    rw [RAMDescriptorWriter.records_length (s := 25) _ row (fun _ => rfl), List.length_range, Nat.mul_comm]
  have hx : R x := by
    have he : update p (x.regs cursor) (x.regs r) = p := by
      have h : x.regs r = p.columnRank := hr.hRank
      rw [hinit, h]
      cases p
      simp [update]
    exact ⟨he.symm ▸ hr, hstop, hb, hdata⟩
  have hstep (y : Data 47) (hy : R y) (hk : y.regs cursor < n)
      (hp' : y.regs out = outBase + ((List.range (y.regs cursor)).flatMap row).length) :
      let k := y.regs cursor
      let start := y.regs out
      ∃ z, ExecWithin w step y z 81 ∧ R z ∧ z.regs cursor = k + 1 ∧
        z.regs out = start + (row k).length ∧ Block.HoldsList start (row k) z.mem ∧
        ∀ a, a < start ∨ start + (row k).length ≤ a → z.mem a = y.mem a := by
    let k := y.regs cursor
    change k < ranks.length at hk
    let c := ranks[k]
    let q := update p k (y.regs r)
    have he : v k = c.val := by simp only [v, c, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
    have hread : y.mem (base + k) = c.val := by
      have h := hy.2.2.2.get k (by rwa [List.length_map])
      simpa only [c, List.getElem_map] using h
    have haddr : Fits w (base + k) := hf.of_le (by omega)
    have hnext : Fits w (k + 1) := hf.of_le (by omega)
    have hcap : Fits w (y.regs out + 25) := hf.of_le (by rw [hp', hp]; change k < ranks.length at hk; omega)
    have hoff' : Fits w (q.offset + 1) := hoff.of_le (show p.offset + k + 1 ≤ p.offset + ranks.length by omega)
    have hq : update q 0 c.val = update p k c.val := by simp [q, update]
    have hq' : update q 1 c.val = update p (k + 1) c.val := by simp [q, update, Nat.add_assoc]
    have hs : SpaceFor cfg w (update q 0 c.val) := hq.symm ▸ hspace ⟨k, hk⟩
    obtain ⟨z, hz, hzr, hzi, hzs, hzt, hzo, hzw, hzf⟩ := step_execFor cfg q c y hy.1 hy.2.2.1 rfl haddr
      hread hs hm hcap hoff' hnext
    have hrank : z.regs r = c.val := hzr.hRank
    have hnew : update p (z.regs cursor) (z.regs r) = update q 1 c.val := by rw [hzi, hrank, hq']
    have hm : Block.HoldsList base (ranks.map Fin.val) z.mem := by
      apply hy.2.2.2.frame
      intro a hlo hhi
      apply hzf a
      left
      rw [List.length_map] at hhi
      rw [hp']
      omega
    have hwords : row k = wordFor cfg q 0 c := by
      change (update p k (v k)).wordsFor cfg = (update q 0 c.val).wordsFor cfg
      rw [he, hq]
    refine ⟨z, hz, ⟨hnew.symm ▸ hzr, hzs.trans hy.2.1, hzt, hm⟩, hzi, hzo, ?_, hzf⟩
    change Block.HoldsList (y.regs out) (row k) z.mem
    rwa [hwords]
  obtain ⟨y, hy, hR, hyi, hyd, hym, hyf⟩ := RAMDescriptorWriter.stream_exec_cost cursor stop out step
    row R (fun _ => 81) (fun k => 83 * (n - k)) x hx hinit ho (fun _ h => h.2.1) (by
      intro k hk
      omega) hstep
  have he : (List.range n).flatMap row = recordsFor cfg p ranks := by
    unfold recordsFor
    simp only [List.flatMap_def]
    congr 1
    apply List.ext_getElem
    · simp [n]
    · intro i hi hi'
      have h : i < ranks.length := by simpa only [List.length_map, List.length_range, n] using hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.zero_add,
        row, v, wordFor, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
  rw [he] at hyd hym hyf
  have hyR := hR.1
  rw [hyi] at hyR
  exact ⟨y, by simpa only [code, Nat.sub_zero, n] using hy, hyR, hR.2.1, hR.2.2.1, hyd, hym, hyf⟩

end Rubik.Cube.Slotnet61.SelectorRanks
