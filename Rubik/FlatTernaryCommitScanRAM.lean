module

public import Rubik.FlatTernaryRowCommitRAM
public import Rubik.RAMRegisterHeader
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Advance the three disjoint counter arrays for the same chosen row. -/

@[expose] public section

namespace Rubik.Flat.Ternary.CommitScanRAM

open Cslib.WordRAM RowCommitRAM

def bank (r : Fin 21) : Fin 24 := Fin.castLE (by decide) r
private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev cursor : Fin 24 := 21
abbrev stop : Fin 24 := 22
abbrev unit : Fin 24 := 23
abbrev choice := bank rank
abbrev f (r : Fin 9) : Fin 24 := bank (flagsBank r)
abbrev c (r : Fin 9) : Fin 24 := bank (countersBank r)

structure Layout where
  columns : ℕ
  source : ℕ
  counts : ℕ
  scratch : ℕ
  flags : ℕ

/-- Each candidate has three adjacent 16-entry flag tables. -/
def fields (l : Layout) (k : Fin 3) : List (Fin 24 × ℕ) :=
  [(bank firstTable, l.flags + 16 * k.val),
   (f RowFlagsRAM.limit, l.columns), (f RowFlagsRAM.source, l.source),
   (f RowFlagsRAM.target, l.scratch), (f RowFlagsRAM.one, 1), (f RowFlagsRAM.index, 0),
   (c CountersRAM.limit, l.columns), (c CountersRAM.counters, l.counts + k.val * l.columns),
   (c CountersRAM.flags, l.scratch), (c CountersRAM.one, 1), (c CountersRAM.index, 0)]

def registers : List (Fin 24) := (fields ⟨0, 0, 0, 0, 0⟩ 0).map Prod.fst

def body : Code .standard 24 := RowCommitRAM.code.rename bank

def code : Code .standard 24 := RAMRegisterHeader.stream cursor stop unit registers body

def flagAddress (l : Layout) (pick : Fin 12) (k : Fin 3) (q : ℕ) : ℕ :=
  l.flags + 16 * k.val + 48 * pick.val + q

structure Valid (W bound : ℕ) (l : Layout) (pick : Fin 12) (mem : ℕ → ℕ) : Prop where
  source : l.source + l.columns ≤ l.counts
  table : l.flags + 576 ≤ l.counts
  scratch : l.counts + 3 * l.columns ≤ l.scratch
  space : Fits W (l.scratch + l.columns)
  value : Fits W (bound + 1)
  stride : Fits W 48
  orbits : ∀ j < l.columns, mem (l.source + j) < 16
  flags : ∀ k : Fin 3, ∀ q < 16, mem (flagAddress l pick k q) ≤ 1

private theorem flag_lt {l : Layout} {pick : Fin 12} {k : Fin 3} {q : ℕ}
    (hq : q < 16) : flagAddress l pick k q < l.flags + 576 := by
  have hp := pick.isLt
  have hk := k.isLt
  unfold flagAddress
  omega

private theorem body_exec {W bound : ℕ} (l : Layout) (pick : Fin 12) (k : Fin 3)
    (x : Data 24) (hf : ∀ z ∈ fields l k, x.regs z.1 = z.2)
    (hr : x.regs choice = pick.val) (h : Valid W bound l pick x.mem)
    (hcount : ∀ j < l.columns, x.mem (l.counts + k.val * l.columns + j) ≤ bound) :
    ∃ y, ExecWithin W body x y (18 * l.columns + 7) ∧
      y.regs cursor = x.regs cursor ∧ y.regs stop = x.regs stop ∧ y.regs unit = x.regs unit ∧
      y.regs choice = x.regs choice ∧
      (∀ j < l.columns, y.mem (l.counts + k.val * l.columns + j) =
        x.mem (l.counts + k.val * l.columns + j) +
          x.mem (flagAddress l pick k (x.mem (l.source + j)))) ∧
      ∀ a, ¬(l.counts + k.val * l.columns ≤ a ∧ a < l.counts + k.val * l.columns + l.columns) →
        ¬(l.scratch ≤ a ∧ a < l.scratch + l.columns) → y.mem a = x.mem a := by
  let b := l.counts + k.val * l.columns
  let t := l.flags + 16 * k.val
  have hi : Input (x.comap bank) l.columns l.source b l.scratch t pick.val :=
    ⟨hr, hf (bank firstTable, t) (by simp [fields, t]),
      hf (f RowFlagsRAM.limit, l.columns) (by simp [fields]),
      hf (f RowFlagsRAM.source, l.source) (by simp [fields]),
      hf (f RowFlagsRAM.target, l.scratch) (by simp [fields]),
      hf (f RowFlagsRAM.one, 1) (by simp [fields]),
      hf (f RowFlagsRAM.index, 0) (by simp [fields]),
      ⟨hf (c CountersRAM.limit, l.columns) (by simp [fields]),
        hf (c CountersRAM.counters, b) (by simp [fields, b]),
        hf (c CountersRAM.flags, l.scratch) (by simp [fields]),
        hf (c CountersRAM.one, 1) (by simp [fields])⟩,
      hf (c CountersRAM.index, 0) (by simp [fields])⟩
  have hb : b + l.columns ≤ l.scratch := by
    have hk := Nat.mul_le_mul_right l.columns (show k.val + 1 ≤ 3 from k.isLt)
    rw [Nat.add_mul, Nat.one_mul] at hk
    have := h.scratch
    unfold b
    omega
  have ht : t + 48 * pick.val + 16 ≤ l.scratch := by
    have hflag := flag_lt (l := l) (pick := pick) (k := k) (q := 15) (by decide)
    unfold flagAddress at hflag
    have := h.table
    have := h.scratch
    unfold t
    omega
  obtain ⟨y, hy, ⟨hchoice, hout, hmem⟩, hframe⟩ := ExecWithin.rename_post bank_injective
    (RowCommitRAM.exec (x.comap bank) hi (by have := h.source; have := h.scratch; omega) hb ht h.space h.value h.stride
      h.orbits (h.flags k) hcount)
  have hkeep (r : Fin 24) (hr : 21 ≤ r.val) : y.regs r = x.regs r := hframe _ (fun j he => by
    have hv := congrArg Fin.val he
    change j.val = r.val at hv
    omega)
  exact ⟨y, hy, hkeep _ (by decide), hkeep _ (by decide), hkeep _ (by decide), hchoice, hout, hmem⟩

private theorem offset_lt (l : Layout) (k : Fin 3) (j : ℕ) (hj : j < l.columns) :
    l.counts + k.val * l.columns + j < l.counts + 3 * l.columns := by
  have h := Nat.mul_le_mul_right l.columns (show k.val + 1 ≤ 3 from k.isLt)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

private theorem blocks_disjoint (l : Layout) (k a : Fin 3) (j : ℕ) (hj : j < l.columns)
    (h : a ≠ k) :
    ¬(l.counts + k.val * l.columns ≤ l.counts + a.val * l.columns + j ∧
      l.counts + a.val * l.columns + j < l.counts + k.val * l.columns + l.columns) := by
  have he : a.val ≠ k.val := fun hval => h (Fin.ext hval)
  rcases lt_or_gt_of_ne he with hak | hka
  · have hmul := Nat.mul_le_mul_right l.columns (show a.val + 1 ≤ k.val from hak)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · have hmul := Nat.mul_le_mul_right l.columns (show k.val + 1 ≤ a.val from hka)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Apply the flags of the selected preparation to all three counters. -/
theorem exec {W bound base : ℕ} (l : Layout) (pick : Fin 12) (x : Data 24)
    (h : Valid W bound l pick x.mem) (hb : base + 33 ≤ l.counts)
    (hcount : ∀ k : Fin 3, ∀ j < l.columns, x.mem (l.counts + k.val * l.columns + j) ≤ bound)
    (headers : ∀ k : Fin 3, Block.HoldsList (base + k.val * 11) ((fields l k).map Prod.snd) x.mem)
    (hstart : x.regs cursor = base) (hstop : x.regs stop = base + 33)
    (h1 : x.regs unit = 1) (hr : x.regs choice = pick.val) :
    ∃ y, ExecWithin W code x y (54 * l.columns + 98) ∧ y.regs choice = pick.val ∧
      (∀ k : Fin 3, ∀ j < l.columns, y.mem (l.counts + k.val * l.columns + j) =
        x.mem (l.counts + k.val * l.columns + j) +
          x.mem (flagAddress l pick k (x.mem (l.source + j)))) ∧
      ∀ a, ¬(l.counts ≤ a ∧ a < l.counts + 3 * l.columns) →
        ¬(l.scratch ≤ a ∧ a < l.scratch + l.columns) → y.mem a = x.mem a := by
  let stable (a : ℕ) := ¬(l.counts ≤ a ∧ a < l.counts + 3 * l.columns) ∧
    ¬(l.scratch ≤ a ∧ a < l.scratch + l.columns)
  let P (i : ℕ) (z : Data 24) :=
    z.regs choice = pick.val ∧
    (∀ k : Fin 3, ∀ j < l.columns, z.mem (l.counts + k.val * l.columns + j) =
      x.mem (l.counts + k.val * l.columns + j) +
        if k.val < i then x.mem (flagAddress l pick k (x.mem (l.source + j))) else 0) ∧
    ∀ a, stable a → z.mem a = x.mem a
  have hstable (a : ℕ) (ha : a < l.counts) : stable a := by
    have hs := h.scratch
    exact ⟨by omega, by omega⟩
  have hP : P 0 x := ⟨hr, by simp, fun _ _ => rfl⟩
  have hbody (k : Fin 3) (z a : Data 24) (hz : P k.val z) (hm : a.mem = z.mem)
      (hreg : ∀ j, j ≠ cursor → j ∉ registers → a.regs j = z.regs j)
      (hfields : ∀ p ∈ fields l k, a.regs p.1 = p.2) :
      ∃ y, ExecWithin W body a y (18 * l.columns + 7) ∧ P (k.val + 1) y ∧
        y.regs cursor = a.regs cursor ∧ y.regs stop = a.regs stop ∧ y.regs unit = a.regs unit := by
    have hread (p : ℕ) (hp : p < l.counts) : a.mem p = x.mem p :=
      (congrFun hm p).trans (hz.2.2 p (hstable p hp))
    have hcounts (j : ℕ) (hj : j < l.columns) :
        a.mem (l.counts + k.val * l.columns + j) = x.mem (l.counts + k.val * l.columns + j) := by
      rw [hm, hz.2.1 k j hj, ite_eq_right (lt_irrefl _), Nat.add_zero]
    have hv : Valid W bound l pick a.mem :=
      { h with
        orbits := fun j hj => by rw [hread _ (by have := h.source; omega)]; exact h.orbits j hj
        flags := fun t q hq => by
          rw [hread _ ((flag_lt hq).trans_le h.table)]
          exact h.flags t q hq }
    obtain ⟨y, hy, hcur, hstop', hunit, hchoice, hnew, hframe⟩ :=
      body_exec l pick k a hfields ((hreg _ (by decide) (by decide)).trans hz.1) hv
        (fun j hj => hcounts j hj ▸ hcount k j hj)
    refine ⟨y, hy, ⟨hchoice.trans ((hreg _ (by decide) (by decide)).trans hz.1), ?_, ?_⟩,
      hcur, hstop', hunit⟩
    · intro t j hj
      by_cases he : t = k
      · subst t
        rw [hnew j hj, hcounts j hj, hread (l.source + j) (by have := h.source; omega),
          hread _ ((flag_lt (h.orbits j hj)).trans_le h.table), ite_eq_left (Nat.lt_succ_self _)]
      · have hlt := offset_lt l t j hj
        rw [hframe _ (blocks_disjoint l k t j hj he) (by have := h.scratch; omega),
          hm, hz.2.1 t j hj]
        have ht : t.val < k.val + 1 ↔ t.val < k.val := by
          have hh : t.val ≠ k.val := fun h' => he (Fin.ext h')
          omega
        by_cases hk : t.val < k.val <;> simp [hk, ht]
    · intro p hp
      have hk : k.val * l.columns + l.columns ≤ 3 * l.columns := by
        simpa only [Nat.add_mul, one_mul] using
          Nat.mul_le_mul_right l.columns (show k.val + 1 ≤ 3 from k.isLt)
      exact (hframe p (fun hs => hp.1 ⟨by omega, by omega⟩) hp.2).trans
        ((congrFun hm p).trans (hz.2.2 p hp))
  let remaining (i : ℕ) := (18 * l.columns + 32) * (3 - i)
  obtain ⟨y, hy, hfinal⟩ := RAMRegisterHeader.exec_stream cursor stop unit registers body
    (fields l) P (fun _ => 18 * l.columns + 7) remaining x
    (by decide) (by decide) (by decide) (fun _ => rfl) (by decide)
    (h.space.of_le (by change base + 33 ≤ l.scratch + l.columns; have := h.scratch; omega))
    (by
      intro j hj
      change 25 + (18 * l.columns + 7) + remaining (j + 1) ≤ remaining j
      unfold remaining
      rw [show 3 - j = 3 - (j + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega)
    (by
      intro k z hz
      apply (headers k).frame
      intro p hp hp'
      exact hz.2.2 p (hstable p (by
        have hk := k.isLt
        change p < base + k.val * 11 + 11 at hp'
        omega)))
    (fun k z a hz hm _ _ _ hreg hf => hbody k z a hz hm hreg hf)
    (by decide) (by decide) hP hstart hstop h1
  refine ⟨y, hy.mono (by simp [remaining]; omega), hfinal.1, ?_, fun a ha hs => hfinal.2.2 a ⟨ha, hs⟩⟩
  intro k j hj
  simpa only [ite_eq_left k.isLt] using hfinal.2.1 k j hj

end Rubik.Flat.Ternary.CommitScanRAM
