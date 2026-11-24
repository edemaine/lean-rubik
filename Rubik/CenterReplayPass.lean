module

public import Rubik.CenterReplayRAM
public import Rubik.PreprocessTable
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Stream over the color grid and replay exceptional preprocessing in place. -/

@[expose] public section

namespace Rubik.Cube.CenterReplayPass

open Cslib.WordRAM

def bank (r : Fin 10) : Fin 23 := Fin.castLE (by decide) r

private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev cursor : Fin 23 := 10
abbrev limit : Fin 23 := 11
abbrev side : Fin 23 := 12
abbrev colors : Fin 23 := 13
abbrev ids : Fin 23 := 14
abbrev prefixID : Fin 23 := 15
abbrev radix : Fin 23 := 16
abbrev table : Fin 23 := 17
abbrev scratch : Fin 23 := 18
abbrev iReg : Fin 23 := 19
abbrev jReg : Fin 23 := 20
abbrev tmp : Fin 23 := 21
abbrev tmp₂ : Fin 23 := 22
abbrev gc := bank PreprocessLookupRAM.cursor
abbrev gn := bank PreprocessLookupRAM.count
abbrev gk := bank PreprocessLookupRAM.keys
abbrev gt := bank PreprocessLookupRAM.table
abbrev gd := bank PreprocessLookupRAM.dest
abbrev gl := bank PreprocessLookupRAM.live
abbrev g1 := bank PreprocessLookupRAM.one
abbrev g0 := bank PreprocessLookupRAM.zero

def indices : Code .standard 23 := ram[
  iReg ← cursor / side;
  jReg ← cursor % side ]

def orderOffset : Code .standard 23 :=
  .branch (.lt iReg jReg) (.op (.const tmp 24)) (.op (.const tmp 0))

def address : Code .standard 23 := ram[
  tmp₂ ← #48;
  gk ← prefixID * radix;
  tmp ← ids + iReg;
  tmp ← *tmp;
  gk ← gk + tmp;
  gk ← gk * radix;
  tmp ← ids + jReg;
  tmp ← *tmp;
  gk ← gk + tmp;
  gk ← gk * tmp₂;
  ⟪orderOffset⟫;
  gk ← gk + tmp;
  gk ← table + gk ]

def setup : Code .standard 23 := ram[
  gc ← #0;
  gn ← #24;
  gt ← cursor * gn;
  gt ← colors + gt;
  gd ← scratch;
  gl ← #1;
  g1 ← #1;
  g0 ← #0 ]

def applyCell : Code .standard 23 :=
  .seq address (.seq setup (CenterReplayRAM.code.rename bank))

def selected : Code .standard 23 :=
  .branch (.eq iReg jReg) (.op (.copy tmp tmp)) applyCell

def advance : Code .standard 23 := ram[
  tmp ← #1;
  cursor ← cursor + tmp ]

def step : Code .standard 23 := .seq indices (.seq selected advance)

def code : Code .standard 23 := .loop (.lt cursor limit) step

structure Layout where
  m : ℕ
  colors : ℕ
  ids : ℕ
  prefixID : ℕ
  count : ℕ
  radix : ℕ
  table : ℕ
  scratch : ℕ

def colorEnd (l : Layout) : ℕ := l.colors + 24 * (l.m * l.m)
def tableEnd (l : Layout) : ℕ := l.table + 48 * (l.count * l.radix * l.radix)

structure Valid (W : ℕ) (l : Layout) : Prop where
  ids : colorEnd l ≤ l.ids
  table : l.ids + l.m ≤ l.table
  scratch : tableEnd l ≤ l.scratch
  prefixID : l.prefixID < l.count
  radix : 0 < l.radix
  fits : Fits W (l.scratch + 24)

structure Registers (l : Layout) (x : Data 23) : Prop where
  limit : x.regs limit = l.m * l.m
  side : x.regs side = l.m
  colors : x.regs colors = l.colors
  ids : x.regs ids = l.ids
  prefixID : x.regs prefixID = l.prefixID
  radix : x.regs radix = l.radix
  table : x.regs table = l.table
  scratch : x.regs scratch = l.scratch

def replayAddress (l : Layout) (a b : ℕ) (forward : Bool) : ℕ :=
  l.table + ((l.prefixID * l.radix + a) * l.radix + b) * 48 +
    (if forward then 24 else 0)

def replayWord (bound pre a b : ℕ) (forward : Bool) : List (Move 2) :=
  referencePacket 0 (PreprocessTable.outerPacket bound pre) ++
    if forward then referencePacket 1 (PreprocessTable.correction bound a) ++
      referencePacket 2 (PreprocessTable.correction bound b)
    else referencePacket 2 (PreprocessTable.correction bound b) ++
      referencePacket 1 (PreprocessTable.correction bound a)

def Table (l : Layout) (bound : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ a < l.radix, ∀ b < l.radix, ∀ forward (k : Fin 24),
    mem (replayAddress l a b forward + k.val) =
      (CenterReplayRAM.sourceSlot (replayWord bound l.prefixID a b forward) k).val

theorem replayAddress_end {W : ℕ} {l : Layout} (h : Valid W l) {a b : ℕ}
    (ha : a < l.radix) (hb : b < l.radix) (forward : Bool) :
    replayAddress l a b forward + 24 ≤ tableEnd l := by
  have hp : l.prefixID * l.radix + a < l.count * l.radix := by
    have hmul := Nat.mul_le_mul_right l.radix h.prefixID
    rw [Nat.succ_mul] at hmul
    omega
  have hrow : (l.prefixID * l.radix + a) * l.radix + b < l.count * l.radix * l.radix := by
    have hmul := Nat.mul_le_mul_right l.radix hp
    rw [Nat.succ_mul] at hmul
    omega
  cases forward <;> simp [replayAddress, tableEnd, Nat.mul_comm 48] <;> omega

private theorem registers_frame {l : Layout} {x y : Data 23} (h : Registers l x)
    (hf : ∀ r : Fin 23, 11 ≤ r.val → r.val < 19 → y.regs r = x.regs r) :
    Registers l y :=
  ⟨(hf limit (by decide) (by decide)).trans h.limit,
   (hf side (by decide) (by decide)).trans h.side,
   (hf colors (by decide) (by decide)).trans h.colors,
   (hf ids (by decide) (by decide)).trans h.ids,
   (hf prefixID (by decide) (by decide)).trans h.prefixID,
   (hf radix (by decide) (by decide)).trans h.radix,
   (hf table (by decide) (by decide)).trans h.table,
   (hf scratch (by decide) (by decide)).trans h.scratch⟩

private theorem cellEnd_le {l : Layout} {p : ℕ} (hp : p < l.m * l.m) :
    l.colors + 24 * p + 24 ≤ colorEnd l := by
  unfold colorEnd
  omega

set_option maxHeartbeats 1600000 in
private theorem applyCell_exec {W bound : ℕ} (l : Layout) (h : Valid W l)
    (x : Data 23) (hr : Registers l x) (ht : Table l bound x.mem)
    (hi : x.regs iReg < l.m) (hj : x.regs jReg < l.m)
    (hp : x.regs cursor < l.m * l.m)
    (hids : ∀ a < l.m, x.mem (l.ids + a) < l.radix) :
    let a := x.mem (l.ids + x.regs iReg)
    let b := x.mem (l.ids + x.regs jReg)
    let w := replayWord bound l.prefixID a b (decide (x.regs iReg < x.regs jReg))
    let cell := l.colors + 24 * x.regs cursor
    ∃ y, ExecWithin W applyCell x y 488 ∧ Registers l y ∧ y.regs cursor = x.regs cursor ∧
      (∀ k : Fin 24, y.mem (cell + k.val) =
        x.mem (cell + (CenterReplayRAM.sourceSlot w k).val)) ∧
      ∀ a, (a < cell ∨ cell + 24 ≤ a) → (a < l.scratch ∨ l.scratch + 24 ≤ a) →
        y.mem a = x.mem a := by
  let ia := l.ids + x.regs iReg
  let ja := l.ids + x.regs jReg
  let a := x.mem ia
  let b := x.mem ja
  let forward := decide (x.regs iReg < x.regs jReg)
  let off := if forward then 24 else 0
  let cell := l.colors + 24 * x.regs cursor
  let w := replayWord bound l.prefixID a b forward
  let row := replayAddress l a b forward
  let p := l.prefixID * l.radix
  let q := (p + a) * l.radix
  let r := (q + b) * 48
  have ha := hids _ hi
  have hb := hids _ hj
  have hrow := replayAddress_end h ha hb forward
  have hend : tableEnd l ≤ l.scratch := h.scratch
  have hm : l.ids + l.m ≤ l.table := h.table
  have hh : cell + 24 ≤ l.scratch := (cellEnd_le hp).trans
    (h.ids.trans ((Nat.le_add_right ..).trans (hm.trans ((Nat.le_add_right ..).trans hend))))
  have hbase : l.table ≤ row := by unfold row replayAddress; omega
  have hrend : row + 24 ≤ l.scratch := hrow.trans hend
  have hrowFit : Fits W row := h.fits.of_le (by omega)
  have hcellFit : Fits W cell := h.fits.of_le (by omega)
  have hscratch : Fits W l.scratch := h.fits.of_le (by omega)
  have h48 : Fits W 48 := by
    apply h.fits.of_le
    have hc := Nat.lt_of_le_of_lt (Nat.zero_le _) h.prefixID
    have hp : 0 < l.count * l.radix * l.radix := Nat.mul_pos (Nat.mul_pos hc h.radix) h.radix
    have hn : 48 ≤ 48 * (l.count * l.radix * l.radix) :=
      Nat.le_mul_of_pos_right 48 hp
    unfold tableEnd at hend
    omega
  have htw : Fits W 24 := h48.of_le (by decide)
  have h1 : Fits W 1 := h48.of_le (by decide)
  have hia : Fits W ia := h.fits.of_le (by dsimp [ia]; omega)
  have hja : Fits W ja := h.fits.of_le (by dsimp [ja]; omega)
  have hpr : p + a ≤ q := Nat.le_mul_of_pos_right _ h.radix
  have hq : q + b ≤ r := Nat.le_mul_of_pos_right _ (by decide)
  have hroff : Fits W (r + off) := hrowFit.of_le (by
    change r + off ≤ l.table + r + off
    omega)
  have hrFit : Fits W r := hroff.of_le (Nat.le_add_right ..)
  have hqb : Fits W (q + b) := hrFit.of_le hq
  have hqFit : Fits W q := hqb.of_le (Nat.le_add_right ..)
  have hpa : Fits W (p + a) := hqFit.of_le hpr
  have hpFit : Fits W p := hpa.of_le (Nat.le_add_right ..)
  have hcp : Fits W (x.regs cursor * 24) := hcellFit.of_le (by
    rw [Nat.mul_comm]; dsimp [cell]; omega)
  let u := x.set tmp₂ 48 |>.set gk p |>.set tmp ia |>.set tmp a |>.set gk (p + a)
    |>.set gk q |>.set tmp ja |>.set tmp b |>.set gk (q + b) |>.set gk r
    |>.set tmp off |>.set gk (r + off) |>.set gk row
  have hu : ExecWithin W address x u 15 := by
    obtain ⟨_, _, _, xid, xp, xr, xt, _⟩ := hr
    have hrow' : l.table + (r + off) = row := by
      change l.table + (r + off) = l.table + r + off
      omega
    unfold address orderOffset
    by_cases hf : x.regs iReg < x.regs jReg <;>
      simp only [off, forward, hf, decide_true, decide_false, Bool.false_eq_true,
        ite_true, ite_false] at hroff hrow' <;>
      ram_eval [u, p, q, r, ia, ja, a, b, xid, xp, xr, xt, h48, hpFit, hpa, hqFit, hqb,
        hia, hja, hrFit, off, forward, hf, htw, hroff, hrow', hrowFit, fits_zero]
  let v := u.set gc 0 |>.set gn 24 |>.set gt (x.regs cursor * 24) |>.set gt cell
    |>.set gd l.scratch |>.set gl 1 |>.set g1 1 |>.set g0 0
  have hv : ExecWithin W setup u v 8 := by
    have hcur : u.regs cursor = x.regs cursor := by simp +decide [u, bank]
    have hcolors : u.regs colors = l.colors := by simpa +decide [u, bank] using hr.colors
    have hscratch' : u.regs scratch = l.scratch := by simpa +decide [u, bank] using hr.scratch
    have he : l.colors + x.regs cursor * 24 = cell := by simp [cell, Nat.mul_comm]
    unfold setup
    ram_eval [v, hcur, hcolors, hscratch', htw, hcp, hcellFit, hscratch, h1, he, fits_zero]
  have hvr : PreprocessLookupRAM.Registers ⟨24, row, cell, 24, l.scratch⟩ (v.comap bank) := by
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨y, hy, ⟨ho, hm⟩, hyRegs⟩ := ExecWithin.rename_post bank_injective
    (CenterReplayRAM.exec (v.comap bank) w hvr rfl rfl hrend hh h.fits (ht a ha b hb forward))
  have hregs (r : Fin 23) (hlo : 10 ≤ r.val) (hhi : r.val < 19) : y.regs r = x.regs r := by
    have hne (s : Fin 10) : r ≠ bank s := by
      intro he
      have hh := congrArg Fin.val he
      change r.val = s.val at hh
      omega
    have ht₁ : r ≠ tmp := by intro he; simp +decide [he] at hhi
    have ht₂ : r ≠ tmp₂ := by intro he; simp +decide [he] at hhi
    refine (hyRegs r (fun a he => hne a he.symm)).trans ?_
    simp only [v, u, Data.set_regs, Function.update_of_ne (hne _), Function.update_of_ne ht₁,
      Function.update_of_ne ht₂]
  exact ⟨y, hu.seq (hv.seq hy), registers_frame hr (fun r hl hh => hregs r (by omega) hh),
    hregs cursor (by decide) (by decide), ho, hm⟩

/-- The diagonal color cells already contain solved colors. -/
def source {bound : ℕ} (l : Layout) (mem : ℕ → ℕ) (p : ℕ) (k : Fin 24) : Fin 24 :=
  let i := p / l.m
  let j := p % l.m
  if i = j then k
  else CenterReplayRAM.sourceSlot
    (replayWord bound l.prefixID (mem (l.ids + i)) (mem (l.ids + j)) (decide (i < j))) k

set_option maxHeartbeats 900000 in
private theorem step_exec {W bound : ℕ} (l : Layout) (h : Valid W l)
    (x : Data 23) (hr : Registers l x) (ht : Table l bound x.mem)
    (hp : x.regs cursor < l.m * l.m) (hids : ∀ a < l.m, x.mem (l.ids + a) < l.radix) :
    let p := x.regs cursor
    let cell := l.colors + 24 * p
    ∃ y, ExecWithin W step x y 495 ∧ Registers l y ∧ y.regs cursor = p + 1 ∧
      (∀ k : Fin 24, y.mem (cell + k.val) = x.mem (cell + (source (bound := bound) l x.mem p k).val)) ∧
      ∀ a, (a < cell ∨ cell + 24 ≤ a) → (a < l.scratch ∨ l.scratch + 24 ≤ a) →
        y.mem a = x.mem a := by
  let p := x.regs cursor
  let i := p / l.m
  let j := p % l.m
  let cell := l.colors + 24 * p
  have hm : 0 < l.m := Nat.pos_of_ne_zero (by intro he; simp [he] at hp)
  have hi : i < l.m := (Nat.div_lt_iff_lt_mul hm).mpr hp
  have hj : j < l.m := Nat.mod_lt p hm
  have hbound : l.m * l.m ≤ l.scratch + 24 := by
    have ha : colorEnd l ≤ l.ids := h.ids
    have hb : l.ids + l.m ≤ l.table := h.table
    have hc : l.table ≤ l.scratch := (Nat.le_add_right ..).trans h.scratch
    unfold colorEnd at ha
    omega
  have hf : Fits W l.m := h.fits.of_le ((Nat.le_mul_of_pos_right _ hm).trans hbound)
  have hfi := hf.of_le hi.le
  have hfj := hf.of_le hj.le
  let u := x.set iReg i |>.set jReg j
  have hu : ExecWithin W indices x u 2 := by
    have hs := hr.side
    unfold indices
    ram_eval [u, p, i, j, hs, hfi, hfj]
  have hcur : u.regs cursor = p := rfl
  have hui : u.regs iReg = i := rfl
  have huj : u.regs jReg = j := rfl
  have hur : Registers l u := registers_frame hr (by
    intro r hlo hh
    have hni : r ≠ iReg := by intro he; simp +decide [he] at hh
    have hnj : r ≠ jReg := by intro he; simp +decide [he] at hh
    simp only [u, Data.set_regs, Function.update_of_ne hni, Function.update_of_ne hnj])
  have hs : ∃ v, ExecWithin W selected u v 491 ∧ Registers l v ∧ v.regs cursor = p ∧
      (∀ k : Fin 24, v.mem (cell + k.val) = x.mem (cell + (source (bound := bound) l x.mem p k).val)) ∧
      ∀ a, (a < cell ∨ cell + 24 ≤ a) → (a < l.scratch ∨ l.scratch + 24 ≤ a) →
        v.mem a = x.mem a := by
    have he : (Cond.eq iReg jReg).Holds u ↔ i = j := by
      change (u.regs iReg = u.regs jReg) ↔ _
      rw [hui, huj]
    by_cases hij : i = j
    · have hcopy : u.set tmp (u.regs tmp) = u := by cases u; simp [Data.set]
      have hskip : ExecWithin W (.op (.copy tmp tmp) : Code .standard 23) u u 1 := by
        simpa only [hcopy] using (ExecWithin.copy (B := .standard) (w := W)
          (x := u) (d := tmp) (s := tmp))
      refine ⟨u, (ExecWithin.branch_pos (he.mpr hij) hskip).mono (by decide), hur, hcur,
        fun k => ?_, fun _ _ _ => rfl⟩
      simp only [source, u, Data.set_mem, show p / l.m = p % l.m from hij, ite_true]
    · obtain ⟨v, hv, hvr, hvc, hvOut, hvFrame⟩ :=
        applyCell_exec l h u hur ht (hui.symm ▸ hi) (huj.symm ▸ hj) (hcur.symm ▸ hp) hids
      refine ⟨v, (ExecWithin.branch_neg (fun h => hij (he.mp h)) hv).mono (by decide), hvr, hvc.trans hcur,
        ?_, hvFrame⟩
      intro k
      rw [hcur, hui, huj] at hvOut
      simpa only [source, cell, i, j, u, Data.set_mem,
        show p / l.m ≠ p % l.m from hij, ite_false] using hvOut k
  obtain ⟨v, hv, hvr, hvc, hvo, hvf⟩ := hs
  let y := v.set tmp 1 |>.set cursor (p + 1)
  have hfa : Fits W (p + 1) := h.fits.of_le (by dsimp [p]; omega)
  have hfo : Fits W 1 := hfa.of_le (by omega)
  have he : ExecWithin W advance v y 2 := by
    unfold advance
    ram_eval [y, hvc, hfa, hfo]
  refine ⟨y, hu.seq (hv.seq he), registers_frame hvr ?_, rfl, hvo, hvf⟩
  intro r hl hh
  have hnc : r ≠ cursor := by intro he; simp +decide [he] at hl
  have hnt : r ≠ tmp := by intro he; simp +decide [he] at hh
  simp only [y, Data.set_regs, Function.update_of_ne hnc, Function.update_of_ne hnt]

private theorem colorIndex_lt {l : Layout} {p : ℕ} (hp : p < l.m * l.m) (k : Fin 24) :
    l.colors + 24 * p + k.val < colorEnd l := by
  have hh := cellEnd_le hp
  have hk := k.isLt
  omega

set_option maxHeartbeats 1200000 in
/-- Every orbit is visited once. The only writes are the updated colors
and the shared 24-word scratch block. -/
theorem exec {W bound : ℕ} (l : Layout) (h : Valid W l) (x : Data 23)
    (hr : Registers l x) (hc : x.regs cursor = 0)
    (ht : Table l bound x.mem) (hids : ∀ a < l.m, x.mem (l.ids + a) < l.radix) :
    ∃ y, ExecWithin W code x y (497 * (l.m * l.m) + 2) ∧
      (∀ p < l.m * l.m, ∀ k : Fin 24,
        y.mem (l.colors + 24 * p + k.val) =
          x.mem (l.colors + 24 * p + (source (bound := bound) l x.mem p k).val)) ∧
      ∀ a, (a < l.colors ∨ colorEnd l ≤ a) → (a < l.scratch ∨ l.scratch + 24 ≤ a) →
        y.mem a = x.mem a := by
  let P (p : ℕ) (z : Data 23) : Prop :=
    Registers l z ∧
      (∀ j < p, ∀ k : Fin 24, z.mem (l.colors + 24 * j + k.val) =
        x.mem (l.colors + 24 * j + (source (bound := bound) l x.mem j k).val)) ∧
      ∀ a, (a < l.colors ∨ l.colors + 24 * p ≤ a) → (a < l.scratch ∨ l.scratch + 24 ≤ a) →
        z.mem a = x.mem a
  have hct : colorEnd l ≤ l.table := h.ids.trans ((Nat.le_add_right ..).trans h.table)
  have hcs : colorEnd l ≤ l.scratch := hct.trans ((Nat.le_add_right ..).trans h.scratch)
  have hbody (z : Data 23) (hz : P (z.regs cursor) z) (hp : z.regs cursor < l.m * l.m) :
      ∃ y, ExecWithin W step z y 495 ∧ P (z.regs cursor + 1) y ∧
        y.regs cursor = z.regs cursor + 1 := by
    obtain ⟨hzr, hzo, hzf⟩ := hz
    let p := z.regs cursor
    let cell := l.colors + 24 * p
    have hpend : cell + 24 ≤ colorEnd l := cellEnd_le hp
    have hm : 0 < l.m := Nat.pos_of_ne_zero (by intro he; simp [he] at hp)
    have hkey (a : ℕ) (ha : a < l.m) : z.mem (l.ids + a) = x.mem (l.ids + a) := by
      apply hzf _ (Or.inr _) (Or.inl _)
      · have ht := h.ids
        dsimp [cell] at hpend
        omega
      · have ht := h.table
        have hts : l.table ≤ l.scratch := (Nat.le_add_right ..).trans h.scratch
        omega
    have ht' : Table l bound z.mem := by
      intro a ha b hb forward k
      rw [hzf]
      · exact ht a ha b hb forward k
      · right
        have hh : l.table ≤ replayAddress l a b forward := by unfold replayAddress; omega
        dsimp [cell] at hpend
        omega
      · left
        have he := (replayAddress_end h ha hb forward).trans h.scratch
        have hk := k.isLt
        omega
    have hids' (a : ℕ) (ha : a < l.m) : z.mem (l.ids + a) < l.radix := hkey a ha ▸ hids a ha
    obtain ⟨y, hy, hyr, hyc, hyo, hyf⟩ := step_exec l h z hzr ht' hp hids'
    have hs (k : Fin 24) : source (bound := bound) l z.mem p k = source (bound := bound) l x.mem p k := by
      dsimp only [source, p]
      rw [hkey _ ((Nat.div_lt_iff_lt_mul hm).mpr hp), hkey _ (Nat.mod_lt p hm)]
    refine ⟨y, hy, ⟨hyr, ?_, ?_⟩, hyc⟩
    · intro j hj k
      by_cases he : j = p
      · subst j
        rw [hyo k, hs k]
        exact hzf _ (Or.inr (by dsimp [p]; omega))
          (Or.inl ((colorIndex_lt hp _).trans_le hcs))
      · rw [hyf _ (Or.inl _) (Or.inl _)]
        · exact hzo j (by dsimp [p] at he; omega) k
        · have hk := k.isLt
          dsimp [cell, p] at *
          omega
        · apply (colorIndex_lt _ k).trans_le hcs
          dsimp [p] at he
          omega
    · intro a ha hb
      have hcell : a < cell ∨ cell + 24 ≤ a := by dsimp [cell, p]; omega
      exact (hyf a hcell hb).trans (hzf a (by omega) hb)
  have hi : P (x.regs cursor) x := ⟨hr, by simp [hc], fun _ _ _ => rfl⟩
  obtain ⟨y, hy, ⟨_, hyo, hyf⟩, _⟩ := ExecWithin.loop_count P (fun _ h => h.1.limit)
    hbody (by rw [hc]; exact Nat.zero_le _) hi
  exact ⟨y, by simpa only [code, hc, Nat.sub_zero, Nat.mul_comm] using hy, hyo, hyf⟩

set_option maxHeartbeats 800000 in
/-- The streamed gather leaves exactly the center input expected by the
routing program. Local corrections are decoded from the selected identifiers. -/
theorem exec_colors {W bound : ℕ} (l : Layout) (h : Valid W l)
    (q : State l.m) (x : Data 23) (hr : Registers l x) (hc : x.regs cursor = 0)
    (ht : Table l bound x.mem) (hids : ∀ a < l.m, x.mem (l.ids + a) < l.radix)
    (hraw : CenterPlanRAM.InputColors l.colors q x.mem)
    (hneut : ∀ j : Fin l.m, eval (projectMove 0)
      (PreprocessTable.correction bound (x.mem (l.ids + j.val))) = 1) :
    let pre := PreprocessTable.outerPacket bound l.prefixID
    let blocks := fun j : Fin l.m => PreprocessTable.correction bound (x.mem (l.ids + j.val))
    let prep := localPreprocess (depthWord 0 pre) fun j => depthWord j.succ (blocks j)
    ∃ y, ExecWithin W code x y (497 * (l.m * l.m) + 2) ∧
      CenterPlanRAM.InputColors l.colors (execute prep q) y.mem ∧
      ∀ a, (a < l.colors ∨ colorEnd l ≤ a) → (a < l.scratch ∨ l.scratch + 24 ≤ a) →
        y.mem a = x.mem a := by
  let pre := PreprocessTable.outerPacket bound l.prefixID
  let blocks := fun j : Fin l.m => PreprocessTable.correction bound (x.mem (l.ids + j.val))
  obtain ⟨y, hy, ho, hf⟩ := exec l h x hr hc ht hids
  refine ⟨y, hy, ?_, hf⟩
  intro p hp k
  have hm : 0 < l.m := Nat.pos_of_ne_zero (by intro he; simp [he] at hp)
  let i : Fin l.m := ⟨p / l.m, (Nat.div_lt_iff_lt_mul hm).mpr hp⟩
  let j : Fin l.m := ⟨p % l.m, Nat.mod_lt _ hm⟩
  have hpos : i.val * l.m + j.val = p := by
    simpa only [i, j, Nat.mul_comm (p / l.m), Nat.add_comm] using Nat.mod_add_div p l.m
  have horbit {r : State l.m} : CenterPlanRAM.orbitColors r p = CenterPlanRAM.cellColors r i j :=
    hpos ▸ CenterPlanRAM.orbitColors_eq r i j
  rw [ho p hp k, hraw p hp, horbit, horbit]
  by_cases hij : i = j
  · have he : p / l.m = p % l.m := congrArg Fin.val hij
    simp [source, he, CenterPlanRAM.cellColors, hij]
  · have he : p / l.m ≠ p % l.m := fun he => hij (Fin.ext he)
    have hsrc : replayWord bound l.prefixID (x.mem (l.ids + p / l.m))
        (x.mem (l.ids + p % l.m)) (decide (p / l.m < p % l.m)) =
        referenceCenterUpdate pre blocks i j := by
      by_cases hh : i < j
      · have hh' : p / l.m < p % l.m := hh
        simp [replayWord, referenceCenterUpdate, pre, blocks, i, j, hh, hh']
      · have hh' : ¬p / l.m < p % l.m := hh
        simp [replayWord, referenceCenterUpdate, pre, blocks, i, j, hh, hh']
    simp only [source, he, ite_false, hsrc, CenterPlanRAM.cellColors, hij, Function.comp_apply]
    congr 1
    refine (CenterReplayRAM.replayCenterCell_gather pre blocks q hij k).symm.trans ?_
    simpa only [CenterPlanRAM.cellColors, hij, ite_false, Function.comp_apply] using
      (congrFun (replayCenterCell_correct pre blocks hneut q i j) k)

end Rubik.Cube.CenterReplayPass
