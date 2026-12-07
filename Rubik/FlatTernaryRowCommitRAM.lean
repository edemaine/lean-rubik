module

public import Rubik.FlatTernaryRowFlagsRAM
public import Rubik.FlatTernaryCountersRAM
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Install the selected row's flags and advance one counter array. The
candidate rank is used to address its table in the current parity block. -/

@[expose] public section

namespace Rubik.Flat.Ternary.RowCommitRAM

open Cslib.WordRAM

def flagsBank (i : Fin 9) : Fin 21 := Fin.castLE (by decide) i
def countersBank (i : Fin 9) : Fin 21 := Fin.castLE (by decide) (Fin.natAdd 9 i)

private theorem flagsBank_injective : Function.Injective flagsBank := Fin.castLE_injective (by decide)

private theorem countersBank_injective : Function.Injective countersBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

abbrev rank : Fin 21 := 18
abbrev firstTable : Fin 21 := 19
abbrev stride : Fin 21 := 20
abbrev table := flagsBank RowFlagsRAM.table

def point : Code .standard 21 := ram[
  stride ← #48;
  table ← stride * rank;
  table ← firstTable + table ]

def code : Code .standard 21 := .seq point
  (.seq (RowFlagsRAM.code.rename flagsBank) (CountersRAM.code.rename countersBank))

structure Input (x : Data 21) (n src counters scratch tbl pick : ℕ) : Prop where
  rank_eq : x.regs rank = pick
  base_eq : x.regs firstTable = tbl
  flagLimit : (x.comap flagsBank).regs RowFlagsRAM.limit = n
  flagSource : (x.comap flagsBank).regs RowFlagsRAM.source = src
  flagTarget : (x.comap flagsBank).regs RowFlagsRAM.target = scratch
  flagUnit : (x.comap flagsBank).regs RowFlagsRAM.one = 1
  flagIndex : (x.comap flagsBank).regs RowFlagsRAM.index = 0
  counter : CountersRAM.Registers (x.comap countersBank) n counters scratch
  counterIndex : (x.comap countersBank).regs CountersRAM.index = 0

theorem exec {W n src counters scratch tbl pick bound : ℕ} (x : Data 21)
    (hr : Input x n src counters scratch tbl pick)
    (hs : src + n ≤ scratch) (hc : counters + n ≤ scratch)
    (ht : tbl + 48 * pick + 16 ≤ scratch) (haddr : Fits W (scratch + n))
    (hvalue : Fits W (bound + 1)) (hstride : Fits W 48)
    (hraw : ∀ j < n, x.mem (src + j) < 16)
    (hflag : ∀ i < 16, x.mem (tbl + 48 * pick + i) ≤ 1)
    (hcount : ∀ j < n, x.mem (counters + j) ≤ bound) :
    ∃ y, ExecWithin W code x y (18 * n + 7) ∧ y.regs rank = x.regs rank ∧
      (∀ j < n, y.mem (counters + j) =
        x.mem (counters + j) + x.mem (tbl + 48 * pick + x.mem (src + j))) ∧
      ∀ p, ¬(counters ≤ p ∧ p < counters + n) → ¬(scratch ≤ p ∧ p < scratch + n) →
        y.mem p = x.mem p := by
  let offset := 48 * pick
  let addr := tbl + offset
  let a := ((x.set stride 48).set table offset).set table addr
  have hoffset : Fits W offset := haddr.of_le (by unfold offset; omega)
  have haAddr : Fits W addr := haddr.of_le (by unfold addr offset; omega)
  have ha : ExecWithin W point x a 3 := by
    unfold point
    ram_eval [a, addr, offset, hr.rank_eq, hr.base_eq, hstride, hoffset, haAddr]
  have hreg : RowFlagsRAM.Registers (a.comap flagsBank) n src scratch addr :=
    ⟨by simpa +decide [a, Data.comap, flagsBank] using hr.flagLimit,
      by simpa +decide [a, Data.comap, flagsBank] using hr.flagSource,
      by simpa +decide [a, Data.comap, flagsBank] using hr.flagTarget,
      by simp [a, Data.comap, table],
      by simpa +decide [a, Data.comap, flagsBank] using hr.flagUnit⟩
  obtain ⟨b, hb, ⟨_, hbits, hframe⟩, hbreg⟩ := ExecWithin.rename_post flagsBank_injective
    (RowFlagsRAM.exec (a.comap flagsBank) hreg
      (by simpa +decide [a, Data.comap, flagsBank] using hr.flagIndex) hs ht haddr hraw)
  change (∀ p, ¬(scratch ≤ p ∧ p < scratch + n) → b.mem p = x.mem p) at hframe
  change (∀ j < n, b.mem (scratch + j) = x.mem (addr + x.mem (src + j))) at hbits
  have hregs (i : Fin 9) : (b.comap countersBank).regs i = (x.comap countersBank).regs i := by
    rw [show (b.comap countersBank).regs i = b.regs (countersBank i) from rfl]
    rw [hbreg _ (fun j he => by have ho := congrArg Fin.val he; change j.val = 9 + i.val at ho; omega)]
    have hstride' : countersBank i ≠ stride := fun he => by
      have ho := congrArg Fin.val he
      change 9 + i.val = 20 at ho
      omega
    have htable' : countersBank i ≠ table := fun he => by
      have ho := congrArg Fin.val he
      change 9 + i.val = 4 at ho
      omega
    simp [a, Data.comap, Data.set_regs_of_ne, hstride', htable']
  have hbr : CountersRAM.Registers (b.comap countersBank) n counters scratch := by
    obtain ⟨hn, hd, hs, h1⟩ := hr.counter
    exact ⟨(hregs _).trans hn, (hregs _).trans hd, (hregs _).trans hs, (hregs _).trans h1⟩
  have hread (j : ℕ) (hj : j < n) : b.mem (counters + j) = x.mem (counters + j) :=
    hframe _ (by omega)
  have hf (j : ℕ) (hj : j < n) :
      Fits W ((b.comap countersBank).mem (counters + j) + (b.comap countersBank).mem (scratch + j)) := by
    change Fits W (b.mem (counters + j) + b.mem (scratch + j))
    rw [hread j hj, hbits j hj]
    have h₁ := hcount j hj
    have h₂ := hflag _ (hraw j hj)
    exact hvalue.of_le (by unfold addr offset; omega)
  obtain ⟨y, hy, ⟨_, hvalues, hyframe⟩, hyreg⟩ := ExecWithin.rename_post countersBank_injective
    (CountersRAM.exec (b.comap countersBank) hbr ((hregs _).trans hr.counterIndex) hc haddr hf)
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by omega), ?_, ?_, ?_⟩
  · rw [hyreg _ (fun j he => by have hv := congrArg Fin.val he; change 9 + j.val = 18 at hv; omega),
      hbreg _ (fun j he => by have hv := congrArg Fin.val he; change j.val = 18 at hv; omega)]
    simp +decide [a, rank, stride, table, flagsBank, Data.set_regs_of_ne]
  · intro j hj
    have hv := hvalues j hj
    change y.mem (counters + j) = b.mem (counters + j) + b.mem (scratch + j) at hv
    rw [hv, hread j hj, hbits j hj]
  · intro p hp₁ hp₂
    exact (hyframe p hp₁).trans (hframe p hp₂)

end Rubik.Flat.Ternary.RowCommitRAM
