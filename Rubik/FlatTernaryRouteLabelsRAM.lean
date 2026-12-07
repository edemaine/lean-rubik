module

public import Rubik.FlatTernaryBlockLookupRAM
public import Rubik.FlatTernaryRowFlagsRAM
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Translate a block lookup's packed choices into the three column-pass
patterns. An orbit word carries its four colors and both strip parities. -/

@[expose] public section

namespace Rubik.Flat.Ternary.RouteLabelsRAM

open Cslib.WordRAM

def taggedOrbit (p r : Bool) (q : Orbit) : ℕ :=
  32 * p.toNat + 16 * r.toNat + RowFlagsRAM.encodeOrbit q

def allowedWord (word : ℕ) : ℕ :=
  if word < 64 then BlockLookupRAM.bitmap
    (allowed (word.testBit 5) (word.testBit 4) (RowFlagsRAM.decodeOrbit word))
  else 2047

def routeLabel (p r : Bool) (q : Orbit) (a : Fin 11) : ℕ :=
  let first := symbol p r a
  first.val + 4 * ((tailFor p r first q).getD 0).val

def routeTable (key : ℕ) : ℕ :=
  let word := key / 16
  routeLabel (word.testBit 5) (word.testBit 4) (RowFlagsRAM.decodeOrbit word)
    (Fin.ofNat 11 (key % 16))

attribute [local instance] Fintype.decidableForallFintype

theorem taggedOrbit_lt : ∀ (p r : Bool) (q : Orbit), taggedOrbit p r q < 64 := by decide

theorem allowedWord_tagged :
    ∀ (p r : Bool) (q : Orbit), allowedWord (taggedOrbit p r q) = BlockLookupRAM.bitmap (allowed p r q) := by
  decide

theorem routeTable_tagged : ∀ (p r : Bool) (q : Orbit) (a : Fin 11),
    routeTable (16 * taggedOrbit p r q + a.val) = routeLabel p r q a := by
  decide

theorem label_bits (p r : Bool) (q : Orbit) (a : Fin 11) :
    let word := routeLabel p r q a
    word % 4 = (symbol p r a).val ∧
      word.testBit 2 = ((tailFor p r (symbol p r a) q).getD 0).val.testBit 0 ∧
      word.testBit 3 = ((tailFor p r (symbol p r a) q).getD 0).val.testBit 1 := by
  have h : ∀ (first : Fin 3) (tail : Fin 4),
      (first.val + 4 * tail.val) % 4 = first.val ∧
        (first.val + 4 * tail.val).testBit 2 = tail.val.testBit 0 ∧
        (first.val + 4 * tail.val).testBit 3 = tail.val.testBit 1 := by decide
  exact h _ _

abbrev index : Fin 12 := 0
abbrev limit : Fin 12 := 1
abbrev source : Fin 12 := 2
abbrev target : Fin 12 := 3
abbrev table : Fin 12 := 4
abbrev one : Fin 12 := 5
abbrev radix : Fin 12 := 6
abbrev packed : Fin 12 := 7
abbrev digit : Fin 12 := 8
abbrev addr : Fin 12 := 9
abbrev raw : Fin 12 := 10
abbrev value : Fin 12 := 11

def step : Code .standard 12 := ram[
  digit ← packed % radix;
  packed ← packed / radix;
  addr ← source + index;
  raw ← *addr;
  raw ← raw * radix;
  raw ← raw + digit;
  addr ← table + raw;
  value ← *addr;
  addr ← target + index;
  *addr ← value;
  index ← index + one ]

def code : Code .standard 12 := .loop (.lt index limit) step

structure Registers (x : Data 12) (n src dest tbl : ℕ) : Prop where
  limit_eq : x.regs limit = n
  source_eq : x.regs source = src
  target_eq : x.regs target = dest
  table_eq : x.regs table = tbl
  one_eq : x.regs one = 1
  radix_eq : x.regs radix = 16

def labelAt (mem : ℕ → ℕ) (src tbl word i : ℕ) : ℕ :=
  mem (tbl + (16 * mem (src + i) + (word / 16 ^ i) % 16))

/-- Decode the supplied packed mask and emit one table label per input orbit. -/
theorem exec {W n src dest tbl word : ℕ} (x : Data 12)
    (hr : Registers x n src dest tbl) (hi : x.regs index = 0) (hp : x.regs packed = word)
    (hs : src + n ≤ dest) (ht : tbl + 1024 ≤ dest) (haddr : Fits W (dest + n))
    (hword : Fits W word) (hraw : ∀ i < n, x.mem (src + i) < 64) :
    ∃ y, ExecWithin W code x y (13 * n + 2) ∧ Registers y n src dest tbl ∧
      (∀ i < n, y.mem (dest + i) = labelAt x.mem src tbl word i) ∧
      ∀ p, ¬(dest ≤ p ∧ p < dest + n) → y.mem p = x.mem p := by
  let P (i : ℕ) (z : Data 12) : Prop :=
    Registers z n src dest tbl ∧ z.regs packed = word / 16 ^ i ∧
    (∀ j < i, z.mem (dest + j) = labelAt x.mem src tbl word j) ∧
    ∀ p, ¬(dest ≤ p ∧ p < dest + i) → z.mem p = x.mem p
  have hstep (z : Data 12) (hz : P (z.regs index) z) (h : z.regs index < n) :
      ∃ y, ExecWithin W step z y 11 ∧ P (z.regs index + 1) y ∧ y.regs index = z.regs index + 1 := by
    obtain ⟨hzr, hpacked, hpref, hframe⟩ := hz
    let i := z.regs index
    let tail := word / 16 ^ i
    let d := tail % 16
    let rest := tail / 16
    let sa := src + i
    let q := x.mem sa
    let k := q * 16 + d
    let ta := tbl + k
    let v := x.mem ta
    let out := dest + i
    let y := (z.set digit d).set packed rest |>.set addr sa |>.set raw q |>.set raw (q * 16)
      |>.set raw k |>.set addr ta |>.set value v |>.set addr out |>.write out v |>.set index (i + 1)
    have hd : d < 16 := Nat.mod_lt _ (by decide)
    have hq : q < 64 := hraw i h
    have hk : k < 1024 := by unfold k; omega
    have hsa : sa < dest := by unfold sa; omega
    have hta : ta < dest := by unfold ta; omega
    have hqRead : z.mem sa = q := hframe _ (by omega)
    have hvRead : z.mem ta = v := hframe _ (by omega)
    have hdf : Fits W d := haddr.of_le (by omega)
    have hrf : Fits W rest := hword.of_le ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
    have hsf : Fits W sa := haddr.of_le (by omega)
    have hsfQ : Fits W (q * 16) := haddr.of_le (by unfold k at hk; omega)
    have hkf : Fits W k := haddr.of_le (by omega)
    have htf : Fits W ta := haddr.of_le (by omega)
    have hof : Fits W out := haddr.of_le (by unfold out; omega)
    have hincr : Fits W (i + 1) := haddr.of_le (by omega)
    have he : ExecWithin W step z y 11 := by
      unfold step
      ram_eval [y, i, tail, d, rest, sa, q, k, ta, v, out, hpacked, hqRead, hvRead,
        hzr.radix_eq, hzr.source_eq, hzr.table_eq, hzr.target_eq, hzr.one_eq,
        hdf, hrf, hsf, hsfQ, hkf, htf, hof, hincr]
    have hyr : Registers y n src dest tbl := by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hzr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide [y, h₁, h₂, h₃, h₄, h₅, h₆]
    have hrest : rest = word / 16 ^ (i + 1) := by
      simp only [rest, tail, Nat.div_div_eq_div_mul, pow_succ]
    have hv : v = labelAt x.mem src tbl word i := by simp [v, ta, k, q, sa, d, tail, labelAt, Nat.mul_comm]
    have hm : y.mem = Function.update z.mem (dest + i) (labelAt x.mem src tbl word i) := hv ▸ rfl
    obtain ⟨hread, hyframe⟩ := prefix_write_step hpref hframe hm
    refine ⟨y, he, ⟨hyr, ?_, hread, hyframe⟩, by simp [y, i]⟩
    simpa +decide [y] using hrest
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (x := x) P (fun _ h => h.1.limit_eq)
    hstep (by omega) (by rw [hi]; exact ⟨hr, by simpa using hp, by simp, fun _ _ => rfl⟩)
  exact ⟨y, by simpa only [code, hi, Nat.sub_zero, Nat.mul_comm] using he, hy.1, hy.2.2⟩

end Rubik.Flat.Ternary.RouteLabelsRAM
