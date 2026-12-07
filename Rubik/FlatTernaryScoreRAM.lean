module

public import Rubik.FlatTernaryTailTableRAM
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Sum the conditional tail counts for one candidate and one request size. -/

@[expose] public section

namespace Rubik.Flat.Ternary.ScoreRAM

open Cslib.WordRAM TailChoice

abbrev index : Fin 12 := 0
abbrev limit : Fin 12 := 1
abbrev counts : Fin 12 := 2
abbrev flags : Fin 12 := 3
abbrev table : Fin 12 := 4
abbrev last : Fin 12 := 5
abbrev one : Fin 12 := 6
abbrev output : Fin 12 := 7
abbrev addr : Fin 12 := 8
abbrev count : Fin 12 := 9
abbrev digit : Fin 12 := 10
abbrev weight : Fin 12 := 11

def read : Code .standard 12 := ram[
  addr ← counts + index;
  count ← *addr;
  addr ← flags + index;
  digit ← *addr;
  count ← count + digit ]

def clamp : Code .standard 12 := .branch (.lt last count)
  (.op (.copy count last)) (.op (.copy count count))

def accumulate : Code .standard 12 := ram[
  addr ← table + count;
  weight ← *addr;
  output ← output + weight;
  index ← index + one ]

def step : Code .standard 12 := .seq read (.seq clamp accumulate)

def code : Code .standard 12 := .loop (.lt index limit) step

structure Layout where
  columns : ℕ
  counters : ℕ
  increments : ℕ
  tailRow : ℕ
  cap : ℕ

structure Registers (p : Layout) (x : Data 12) : Prop where
  limit_eq : x.regs limit = p.columns
  counts_eq : x.regs counts = p.counters
  flags_eq : x.regs flags = p.increments
  table_eq : x.regs table = p.tailRow
  last_eq : x.regs last = p.cap + 1
  one_eq : x.regs one = 1

def contribution (p : Layout) (yes t : ℕ) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  ways yes p.cap t (mem (p.counters + i) + mem (p.increments + i))

def score (p : Layout) (yes t : ℕ) (mem : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((List.range n).map (contribution p yes t mem)).sum

theorem score_le (p : Layout) {yes : ℕ} (hy : yes ≤ 12) (t : ℕ) (mem : ℕ → ℕ) (n : ℕ) :
    score p yes t mem n ≤ n * 12 ^ t := by
  have h := List.sum_le_length_nsmul ((List.range n).map (contribution p yes t mem))
    (12 ^ t) (by
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact ways_le hy _ _)
  simpa [score, nsmul_eq_mul] using h

private theorem score_succ (p : Layout) (yes t : ℕ) (mem : ℕ → ℕ) (i : ℕ) :
    score p yes t mem (i + 1) = score p yes t mem i + contribution p yes t mem i := by
  simp [score, List.range_succ]

private theorem ways_min (p : Layout) {yes : ℕ} (hy : yes ≤ 12) (t c : ℕ) :
    ways yes p.cap t (min c (p.cap + 1)) = ways yes p.cap t c := by
  by_cases h : c ≤ p.cap + 1
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), TailTableRAM.ways_above hy t _ (by omega),
      TailTableRAM.ways_above hy t _ (by omega)]

private theorem clamp_exec {W a b : ℕ} (x : Data 12)
    (ha : x.regs count = a) (hb : x.regs last = b) :
    ExecWithin W clamp x (x.set count (min a b)) 3 := by
  by_cases h : b < a
  · have hg : (Cond.lt last count).Holds x := by simp [Cond.holds_lt, ha, hb, h]
    have he : ExecWithin W (.op (.copy count last) : Code .standard 12) x (x.set count b) 1 := by
      simpa only [hb] using (ExecWithin.copy (B := .standard) (w := W) (x := x) (d := count) (s := last))
    rw [clamp, min_eq_right h.le]
    exact (ExecWithin.branch_pos hg he).mono (by decide)
  · have hg : ¬(Cond.lt last count).Holds x := by simp [Cond.holds_lt, ha, hb, h]
    have he : ExecWithin W (.op (.copy count count) : Code .standard 12) x (x.set count a) 1 := by
      simpa only [ha] using (ExecWithin.copy (B := .standard) (w := W) (x := x) (d := count) (s := count))
    rw [clamp, min_eq_left (by omega)]
    exact ExecWithin.branch_neg hg he

/-- Read one stored flag and counter per column, then score that candidate
by lookup in the specified row of the already checked tail table. -/
theorem exec {W yes t bound : ℕ} (p : Layout) (x : Data 12) (hr : Registers p x)
    (hi : x.regs index = 0) (ho : x.regs output = 0) (hy : yes ≤ 12)
    (hc : Fits W (p.counters + p.columns)) (hf : Fits W (p.increments + p.columns))
    (ht : Fits W (p.tailRow + p.cap + 1)) (hs : Fits W (p.columns * 12 ^ t))
    (hb : Fits W (bound + 1))
    (hcounts : ∀ i < p.columns, x.mem (p.counters + i) ≤ bound)
    (hflags : ∀ i < p.columns, x.mem (p.increments + i) ≤ 1)
    (htable : ∀ c ≤ p.cap + 1, x.mem (p.tailRow + c) = ways yes p.cap t c) :
    ∃ y, ExecWithin W code x y (14 * p.columns + 2) ∧ Registers p y ∧
      y.regs output = score p yes t x.mem p.columns ∧ y.mem = x.mem := by
  let P (i : ℕ) (z : Data 12) : Prop :=
    Registers p z ∧ z.regs output = score p yes t x.mem i ∧ z.mem = x.mem
  have hstep (z : Data 12) (hz : P (z.regs index) z) (hi' : z.regs index < p.columns) :
      ∃ y, ExecWithin W step z y 12 ∧ P (z.regs index + 1) y ∧
        y.regs index = z.regs index + 1 := by
    obtain ⟨hzr, hzo, hzm⟩ := hz
    let i := z.regs index
    let c := x.mem (p.counters + i)
    let f := x.mem (p.increments + i)
    let ca := p.counters + i
    let fa := p.increments + i
    let sum := c + f
    let a := ((((z.set addr ca).set count c).set addr fa).set digit f).set count sum
    have hca : Fits W ca := hc.of_le (by dsimp [ca]; omega)
    have hfa : Fits W fa := hf.of_le (by dsimp [fa]; omega)
    have hsum : Fits W sum := hb.of_le (by
      have h₁ : c ≤ bound := hcounts i hi'
      have h₂ : f ≤ 1 := hflags i hi'
      unfold sum
      omega)
    have hcval : z.mem ca = c := by rw [hzm]
    have hfval : z.mem fa = f := by rw [hzm]
    have ha : ExecWithin W read z a 5 := by
      unfold read
      ram_eval [a, hzr.counts_eq, hzr.flags_eq, i, ca, fa, sum, hca, hfa, hsum, hcval, hfval]
    let clipped := min sum (p.cap + 1)
    let b := a.set count clipped
    have hclamp : ExecWithin W clamp a b 3 :=
      clamp_exec a (by simp [a]) (by simpa +decide [a] using hzr.last_eq)
    have hbt : b.regs table = p.tailRow := by simpa +decide [b, a] using hzr.table_eq
    have hb1 : b.regs one = 1 := by simpa +decide [b, a] using hzr.one_eq
    have hbi : b.regs index = i := by simp +decide [b, a, i]
    have hbc : b.regs count = clipped := by simp [b]
    have hbo : b.regs output = score p yes t x.mem i := by simpa +decide [b, a, i] using hzo
    let ta := p.tailRow + clipped
    let v := contribution p yes t x.mem i
    have hclipped : clipped ≤ p.cap + 1 := min_le_right _ _
    have hbval : b.mem ta = v := by
      change z.mem _ = _
      rw [hzm, htable _ hclipped]
      exact ways_min p hy t sum
    have hta : Fits W ta := ht.of_le (by dsimp [ta]; omega)
    have hincr : Fits W (i + 1) := hc.of_le (by omega)
    have hout : Fits W (score p yes t x.mem i + v) := by
      rw [← score_succ]
      exact hs.of_le ((score_le p hy t x.mem _).trans (Nat.mul_le_mul_right _ (by omega)))
    let y := (((b.set addr ta).set weight v).set output (score p yes t x.mem i + v)).set index (i + 1)
    have hacc : ExecWithin W accumulate b y 4 := by
      unfold accumulate
      ram_eval [y, ta, hbt, hb1, hbi, hbc, hbo, hbval, hta, hincr, hout]
    obtain ⟨hr₁, hr₂, hr₃, hr₄, hr₅, hr₆⟩ := hzr
    have hyr : Registers p y := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide [y, b, a, hr₁, hr₂, hr₃, hr₄, hr₅, hr₆]
    refine ⟨y, ha.seq (hclamp.seq hacc), ⟨hyr, ?_, hzm⟩, by simp [y, i]⟩
    simpa +decide [y, i, v] using (score_succ p yes t x.mem i).symm
  obtain ⟨y, he, hy', _⟩ := ExecWithin.loop_count (x := x) P (fun _ hp => hp.1.limit_eq)
    hstep (by omega) ⟨hr, by simp [hi, ho, score], rfl⟩
  exact ⟨y, by simpa only [code, hi, Nat.sub_zero, Nat.mul_comm] using he, hy'⟩

end Rubik.Flat.Ternary.ScoreRAM
