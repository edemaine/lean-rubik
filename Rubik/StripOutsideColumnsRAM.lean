module

public import Rubik.StripRecordsRAM
import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Compact sorted records to the columns outside the current superstrip. -/

@[expose] public section

namespace Rubik.StripOutsideColumnsRAM

open Cslib.WordRAM

abbrev cursor : Fin 15 := 0
abbrev limit : Fin 15 := 1
abbrev source : Fin 15 := 2
abbrev dest : Fin 15 := 3
abbrev endAddr : Fin 15 := 4
abbrev side : Fin 15 := 5
abbrev active : Fin 15 := 6
abbrev width : Fin 15 := 7
abbrev strip : Fin 15 := 8
abbrev one : Fin 15 := 9
abbrev addr : Fin 15 := 10
abbrev record : Fin 15 := 11
abbrev column : Fin 15 := 12
abbrev band : Fin 15 := 13
abbrev zero : Fin 15 := 14

def load : Code .standard 15 := ram[
  addr ← source + cursor;
  record ← *addr;
  column ← record % side;
  band ← column / width ]

def append : Code .standard 15 := ram[
  *endAddr ← record;
  endAddr ← endAddr + one ]

def keepCode : Code .standard 15 :=
  .branch (.lt column active)
    (.branch (.eq band strip) (ram[zero ← #0]) append)
    (ram[zero ← #0])

def advance : Code .standard 15 := ram[cursor ← cursor + one]
def step : Code .standard 15 := .seq load (.seq keepCode advance)
def code : Code .standard 15 := .loop (.lt cursor limit) step

def keep (m d w s key : ℕ) : Bool := decide (key % m < d ∧ key % m / w ≠ s)

structure Registers (x : Data 15) (src dst n m d w s : ℕ) : Prop where
  src : x.regs source = src
  dst : x.regs dest = dst
  count : x.regs limit = n
  cols : x.regs side = m
  activeCols : x.regs active = d
  stripWidth : x.regs width = w
  stripIndex : x.regs strip = s
  constOne : x.regs one = 1

private theorem take_succ {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]] := by
  rw [List.take_add, List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]

/-- Scan sorted keys once and preserve their order. The input lies below
the output. Only the retained portion of the output interval is written. -/
theorem exec {W src dst m d w s : ℕ} (x : Data 15) (keys : List ℕ)
    (hr : Registers x src dst keys.length m d w s) (hc : x.regs cursor = 0)
    (hd : x.regs endAddr = dst)
    (hm : 0 < m) (hsep : src + keys.length ≤ dst)
    (hspace : Fits W (dst + keys.length)) (hmFit : Fits W m)
    (hkeys : Block.HoldsList src keys x.mem) :
    ∃ y, ExecWithin W code x y (15 * keys.length + 2) ∧
      let retained := keys.filter (keep m d w s)
      Block.HoldsList dst retained y.mem ∧ y.regs endAddr = dst + retained.length ∧
      ∀ a, a < dst ∨ dst + retained.length ≤ a → y.mem a = x.mem a := by
  let kept (j : ℕ) := (keys.take j).filter (keep m d w s)
  let P (j : ℕ) (y : Data 15) :=
    Registers y src dst keys.length m d w s ∧
    Block.HoldsList dst (kept j) y.mem ∧
    y.regs endAddr = dst + (kept j).length ∧
    ∀ a, a < dst ∨ dst + (kept j).length ≤ a → y.mem a = x.mem a
  have hbody (y : Data 15) (hy : P (y.regs cursor) y) (hi : y.regs cursor < keys.length) :
      ∃ z, ExecWithin W step y z 13 ∧ P (y.regs cursor + 1) z ∧ z.regs cursor = y.regs cursor + 1 := by
    let i := y.regs cursor
    let k := keys[i]
    let col := k % m
    let b := col / w
    let p := dst + (kept i).length
    obtain ⟨⟨hsrc, hdst, hl, hside, ha, hs, hb, h1⟩, hpre, hptr, hframe⟩ := hy
    change ∀ a, a < dst ∨ dst + (kept i).length ≤ a → y.mem a = x.mem a at hframe
    have hiLen : (kept i).length ≤ i := (List.length_filter_le _ _).trans (List.length_take_le ..)
    have hword : y.mem (src + i) = k := (hframe _ (Or.inl (by omega))).trans (hkeys.get i hi)
    have haddr : Fits W (src + i) := hspace.of_le (by omega)
    have hcol : Fits W col := hmFit.of_le (Nat.mod_lt k hm).le
    have hband : Fits W b := hcol.of_le (Nat.div_le_self ..)
    let u := (y.set addr (src + i)).set record k |>.set column col |>.set band b
    have hu : ExecWithin W load y u 4 := by
      unfold load
      ram_eval [u, i, k, col, b, hsrc, hword, hside, hs, haddr, hcol, hband]
    have huc : u.regs column = col := by simp +decide [u]
    have hub : u.regs band = b := by simp [u]
    have hud : u.regs active = d := by simpa +decide [u] using ha
    have hus : u.regs strip = s := by simpa +decide [u] using hb
    have hcFit : Fits W (i + 1) := hspace.of_le (by omega)
    have tp : kept (i + 1) = kept i ++ ([k].filter (keep m d w s)) := by
      dsimp only [kept]
      rw [take_succ (i := i) hi, List.filter_append]
    have hzAdvance (v : Data 15) (hv : v.regs cursor = i) (hv₁ : v.regs one = 1) :
        ExecWithin W advance v (v.set cursor (i + 1)) 1 := by
      unfold advance
      ram_eval [hv, hv₁, hcFit]
    have finish (v : Data 15) (hv : ExecWithin W keepCode u v 8)
        (hvc : v.regs cursor = i) (hv₁ : v.regs one = 1)
        (hreg : Registers v src dst keys.length m d w s)
        (hmem : Block.HoldsList dst (kept (i + 1)) v.mem)
        (hEnd : v.regs endAddr = dst + (kept (i + 1)).length)
        (hframe' : ∀ a, a < dst ∨ dst + (kept (i + 1)).length ≤ a → v.mem a = x.mem a) :
        ∃ z, ExecWithin W step y z 13 ∧ P (i + 1) z ∧ z.regs cursor = i + 1 := by
      let z := v.set cursor (i + 1)
      refine ⟨z, hu.seq (hv.seq (hzAdvance v hvc hv₁)), ⟨?_, hmem, ?_, hframe'⟩, by simp [z]⟩
      exacts [⟨by simpa +decide [z] using hreg.src, by simpa +decide [z] using hreg.dst,
        by simpa +decide [z] using hreg.count, by simpa +decide [z] using hreg.cols,
        by simpa +decide [z] using hreg.activeCols, by simpa +decide [z] using hreg.stripWidth,
        by simpa +decide [z] using hreg.stripIndex, by simpa +decide [z] using hreg.constOne⟩,
        by simpa +decide [z] using hEnd]
    by_cases hvalid : col < d ∧ b ≠ s
    · have hlt : u.regs column < u.regs active := by rw [huc, hud]; exact hvalid.1
      have hne : u.regs band ≠ u.regs strip := by rw [hub, hus]; exact hvalid.2
      have hp : u.regs endAddr = p := by simpa +decide [u, p] using hptr
      have hu1 : u.regs one = 1 := by simpa +decide [u] using h1
      have hrecord : u.regs record = k := by simp +decide [u]
      have hpFit : Fits W p := hspace.of_le (by dsimp [p]; omega)
      have hnFit : Fits W (p + 1) := hspace.of_le (by dsimp [p]; omega)
      let v := (u.write p k).set endAddr (p + 1)
      have hv : ExecWithin W append u v 2 := by
        unfold append
        ram_eval [v, hp, hu1, hrecord, hpFit, hnFit]
      have he : ExecWithin W keepCode u v 8 := by
        unfold keepCode
        exact (ExecWithin.branch_pos (cond := .lt column active) hlt
          (ExecWithin.branch_neg (cond := .eq band strip) hne hv)).mono (by decide)
      have hpre' : kept (i + 1) = kept i ++ [k] := by
        rw [tp]
        simp [keep, col, b, hvalid]
      refine finish v he (by simp +decide [v, u, i]) (by simpa +decide [v, u] using h1) ?_ ?_ ?_ ?_
      · exact ⟨by simpa +decide [v, u] using hsrc, by simpa +decide [v, u] using hdst,
          by simpa +decide [v, u] using hl, by simpa +decide [v, u] using hside,
          by simpa +decide [v, u] using ha, by simpa +decide [v, u] using hs,
          by simpa +decide [v, u] using hb, by simpa +decide [v, u] using h1⟩
      · rw [hpre']
        exact hpre.append_one k
      · simp [v, hpre', p, Nat.add_assoc]
      · intro a hh
        rw [hpre', List.length_append, List.length_singleton] at hh
        change Function.update y.mem p k a = _
        rw [Function.update_of_ne (by dsimp [p]; omega)]
        exact hframe a (by omega)
    · let v := u.set zero 0
      have hskip : ExecWithin W (ram[zero ← #0] : Code .standard 15) u v 1 :=
        ExecWithin.const (fits_zero W)
      have he : ExecWithin W keepCode u v 8 := by
        unfold keepCode
        by_cases h : col < d
        · have hlt : u.regs column < u.regs active := by rwa [huc, hud]
          have heq : u.regs band = u.regs strip := by
            rw [hub, hus]
            by_contra hn
            exact hvalid ⟨h, hn⟩
          exact (ExecWithin.branch_pos (cond := .lt column active) hlt
            (ExecWithin.branch_pos (cond := .eq band strip) heq hskip)).mono (by decide)
        · have hlt : ¬ u.regs column < u.regs active := by rwa [huc, hud]
          exact (ExecWithin.branch_neg (cond := .lt column active) hlt hskip).mono (by decide)
      have hpre' : kept (i + 1) = kept i := by
        rw [tp]
        simp [keep, col, b, hvalid]
      refine finish v he (by simp +decide [v, u, i]) (by simpa +decide [v, u] using h1) ?_ ?_ ?_ ?_
      · exact ⟨by simpa +decide [v, u] using hsrc, by simpa +decide [v, u] using hdst,
          by simpa +decide [v, u] using hl, by simpa +decide [v, u] using hside,
          by simpa +decide [v, u] using ha, by simpa +decide [v, u] using hs,
          by simpa +decide [v, u] using hb, by simpa +decide [v, u] using h1⟩
      · rw [hpre']
        exact hpre
      · rw [hpre']
        simpa +decide [v, u, p] using hptr
      · rw [hpre']
        exact hframe
  have hstart : P (x.regs cursor) x := by
    rw [hc]
    exact ⟨hr, by simpa only [kept, List.take_zero, List.filter_nil] using Block.holdsList_nil dst x.mem, by simpa [kept] using hd, fun _ _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1.count) hbody (by omega) hstart
  refine ⟨y, by simpa [code, hc, Nat.mul_comm] using he, ?_⟩
  simpa only [P, kept, List.take_length] using hy.2

end Rubik.StripOutsideColumnsRAM
