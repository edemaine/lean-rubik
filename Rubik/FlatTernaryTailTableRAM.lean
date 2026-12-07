module

public import Rubik.FlatTernaryTailChoice
public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Fill the integer row-selection table in increasing order of the remaining
row count. Counters above the cap share one final column. -/

@[expose] public section

namespace Rubik.Flat.Ternary.TailTableRAM

open Cslib.WordRAM TailChoice

abbrev index : Fin 15 := 0
abbrev limit : Fin 15 := 1
abbrev base : Fin 15 := 2
abbrev stride : Fin 15 := 3
abbrev cutoff : Fin 15 := 4
abbrev incrementing : Fin 15 := 5
abbrev stationary : Fin 15 := 6
abbrev one : Fin 15 := 7
abbrev dest : Fin 15 := 8
abbrev counter : Fin 15 := 9
abbrev addr : Fin 15 := 10
abbrev same : Fin 15 := 11
abbrev next : Fin 15 := 12
abbrev value : Fin 15 := 13
abbrev scratch : Fin 15 := 14

def position : Code .standard 15 := ram[
  dest ← base + index;
  counter ← index % stride ]

def initialValue : Code .standard 15 := .branch (.lt cutoff counter)
  (ram[value ← #1]) (ram[value ← #0])

def readPrevious : Code .standard 15 := ram[
  scratch ← index - stride;
  addr ← base + scratch;
  same ← *addr ]

def readNext : Code .standard 15 := .branch (.lt cutoff counter)
  (.op (.copy next same))
  (ram[addr ← addr + one; next ← *addr])

def combine : Code .standard 15 := ram[
  same ← same * stationary;
  next ← next * incrementing;
  value ← same + next ]

def recurrence : Code .standard 15 := .seq readPrevious (.seq readNext combine)

def finish : Code .standard 15 := ram[
  *dest ← value;
  index ← index + one ]

def step : Code .standard 15 :=
  .seq position (.seq (.branch (.lt index stride) initialValue recurrence) finish)

def code : Code .standard 15 := .loop (.lt index limit) step

def length (cap steps : ℕ) : ℕ := (steps + 1) * (cap + 2)

def entry (yes cap i : ℕ) : ℕ := ways yes cap (i / (cap + 2)) (i % (cap + 2))

theorem ways_above {yes cap : ℕ} (hy : yes ≤ 12) (t c : ℕ) (hc : cap < c) :
    ways yes cap t c = 12 ^ t := by
  induction t generalizing c with
  | zero => simp [ways, hc]
  | succ t ih =>
    rw [ways, ih c hc, ih (c + 1) (by omega), ← Nat.add_mul, Nat.sub_add_cancel hy,
      pow_succ, Nat.mul_comm]

structure Registers (x : Data 15) (start yes cap steps : ℕ) : Prop where
  start_eq : x.regs base = start
  stride_eq : x.regs stride = cap + 2
  limit_eq : x.regs limit = length cap steps
  cap_eq : x.regs cutoff = cap
  yes_eq : x.regs incrementing = yes
  no_eq : x.regs stationary = 12 - yes
  one_eq : x.regs one = 1

private theorem value_exec {W start yes cap steps i : ℕ} (x : Data 15)
    (hr : Registers x start yes cap steps) (hi : x.regs index = i) (hl : i < length cap steps)
    (hc : x.regs counter = i % (cap + 2)) (hy : yes ≤ 12)
    (haddr : Fits W (start + length cap steps)) (hword : Fits W (12 + 12 ^ steps))
    (hread : ∀ j < i, x.mem (start + j) = entry yes cap j) :
    ∃ y, ExecWithin W (.branch (.lt index stride) initialValue recurrence) x y 12 ∧
      y.regs value = entry yes cap i ∧ y.mem = x.mem ∧
      (∀ r, r ≠ scratch → r ≠ addr → r ≠ same → r ≠ next → r ≠ value → y.regs r = x.regs r) := by
  let d := cap + 2
  let c := i % d
  let t := i / d
  have hd : 0 < d := by simp [d]
  have hcd : c < d := Nat.mod_lt _ hd
  have htd : t ≤ steps := by
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).2 hl)
  have hzero : Fits W 0 := fits_zero W
  have hone : Fits W 1 := hword.of_le ((by decide : 1 ≤ 12).trans (Nat.le_add_right _ _))
  have hg : (Cond.lt index stride).Holds x ↔ i < d := by
    simp [Cond.holds_lt, hi, hr.stride_eq, d]
  by_cases hsmall : i < d
  · have ht : t = 0 := Nat.div_eq_of_lt hsmall
    by_cases hcap : cap < c
    · let y := x.set value 1
      have hguard : (Cond.lt cutoff counter).Holds x := by
        simpa [Cond.holds_lt, hr.cap_eq, hc, c, d] using hcap
      have hval : y.regs value = entry yes cap i := by
        change y.regs value = ways yes cap t c
        simp [y, ways, ht, hcap]
      exact ⟨y, (ExecWithin.branch_pos (hg.2 hsmall)
        (ExecWithin.branch_pos hguard (ExecWithin.const hone))).mono (by decide),
        hval, rfl, fun r _ _ _ _ hv => Data.set_regs_of_ne hv _⟩
    · let y := x.set value 0
      have hguard : ¬(Cond.lt cutoff counter).Holds x := by
        simpa [Cond.holds_lt, hr.cap_eq, hc, c, d] using hcap
      have hval : y.regs value = entry yes cap i := by
        change y.regs value = ways yes cap t c
        simp [y, ways, ht, hcap]
      exact ⟨y, (ExecWithin.branch_pos (hg.2 hsmall)
        (ExecWithin.branch_neg hguard (ExecWithin.const hzero))).mono (by decide),
        hval, rfl, fun r _ _ _ _ hv => Data.set_regs_of_ne hv _⟩
  · have ht : 0 < t := (Nat.le_div_iff_mul_le hd).2 (by simpa using Nat.le_of_not_gt hsmall)
    let prev := i - d
    let row := t - 1
    have hsplit : d * t + c = i := Nat.div_add_mod _ _
    have hprev : d * row + c = prev := by
      have hmul : d * t = d * row + d := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      unfold prev
      omega
    have hp : prev < i := by unfold prev; omega
    have hpdiv : prev / d = row := by rw [← hprev, Nat.mul_add_div hd, Nat.div_eq_of_lt hcd, add_zero]
    have hpmod : prev % d = c := by rw [← hprev, Nat.mul_add_mod, Nat.mod_eq_of_lt hcd]
    let a := ways yes cap row c
    let b := ways yes cap row (c + 1)
    have hra : x.mem (start + prev) = a := by
      rw [hread _ hp]
      change ways yes cap (prev / d) (prev % d) = a
      rw [hpdiv, hpmod]
    let s := ((x.set scratch prev).set addr (start + prev)).set same a
    have hprevFit : Fits W prev := haddr.of_le (by omega)
    have hpFit : Fits W (start + prev) := haddr.of_le (by omega)
    have hs : ExecWithin W readPrevious x s 3 := by
      unfold readPrevious
      ram_eval [s, hi, hr.stride_eq, hr.start_eq, prev, d, hprevFit, hpFit, hra]
    have hsMem : s.mem = x.mem := rfl
    have hst : s.regs same = a := by simp [s]
    have hsa : s.regs addr = start + prev := by simp +decide [s]
    have hscap : s.regs cutoff = cap := by simpa +decide [s] using hr.cap_eq
    have hsc : s.regs counter = c := by simpa +decide [s, c, d] using hc
    obtain ⟨v, hv, hva, hvb, hvm, hframe⟩ :
        ∃ v, ExecWithin W readNext s v 4 ∧ v.regs same = a ∧ v.regs next = b ∧
          v.mem = x.mem ∧
          (∀ r, r ≠ addr → r ≠ next → v.regs r = s.regs r) := by
      by_cases hcap : cap < c
      · have hab : a = b := (ways_above hy row c hcap).trans
          (ways_above hy row (c + 1) (by omega)).symm
        let v := s.set next a
        have hguard : (Cond.lt cutoff counter).Holds s := by simpa [Cond.holds_lt, hscap, hsc] using hcap
        have hv : ExecWithin W (.op (.copy next same) : Code .standard 15) s v 1 := by
          simpa only [v, hst] using (ExecWithin.copy (B := .standard) (w := W) (x := s) (d := next) (s := same))
        exact ⟨v, (ExecWithin.branch_pos hguard hv).mono (by decide), by simpa +decide [v] using hst,
          by simp [v, hab], rfl, fun r _ hn => Data.set_regs_of_ne hn _⟩
      · have hnext : c + 1 < d := by dsimp [d]; omega
        have hpnext : prev + 1 < i := by dsimp [prev, d]; omega
        have hnval : s.mem (start + prev + 1) = b := by
          rw [hsMem, Nat.add_assoc, hread _ hpnext]
          have he : prev + 1 = d * row + (c + 1) := by omega
          change ways yes cap ((prev + 1) / d) ((prev + 1) % d) = b
          rw [he, Nat.mul_add_div hd, Nat.div_eq_of_lt hnext, add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hnext]
        let v := (s.set addr (start + prev + 1)).set next b
        have hguard : ¬(Cond.lt cutoff counter).Holds s := by simpa [Cond.holds_lt, hscap, hsc] using hcap
        have hnFit : Fits W (start + prev + 1) := haddr.of_le (by omega)
        have hs1 : s.regs one = 1 := by simpa +decide [s] using hr.one_eq
        have hv : ExecWithin W (ram[addr ← addr + one; next ← *addr] : Code .standard 15) s v 2 := by
          ram_eval [v, hsa, hs1, hnFit, hnval]
        exact ⟨v, (ExecWithin.branch_neg hguard hv).mono (by decide),
          by simpa +decide [v] using hst, by simp [v], rfl,
          fun r ha hn => by simp [v, Data.set_regs_of_ne hn, Data.set_regs_of_ne ha]⟩
    let left := a * (12 - yes)
    let right := b * yes
    have htotal : left + right = entry yes cap i := by
      change left + right = ways yes cap t c
      have ht' : t = row + 1 := by unfold row; omega
      rw [ht', ways]
      simp [left, right, a, b, Nat.mul_comm]
    have hfits : Fits W (left + right) := hword.of_le (by
      rw [htotal]
      exact (ways_le hy t c).trans
        ((Nat.pow_le_pow_right (by decide) htd).trans (by omega)))
    let y := ((v.set same left).set next right).set value (left + right)
    have hvno : v.regs stationary = 12 - yes := by
      rw [hframe stationary (by decide) (by decide)]
      simpa +decide [s] using hr.no_eq
    have hvyes : v.regs incrementing = yes := by
      rw [hframe incrementing (by decide) (by decide)]
      simpa +decide [s] using hr.yes_eq
    have hf₁ : Fits W left := hfits.of_le (by omega)
    have hf₂ : Fits W right := hfits.of_le (by omega)
    have hyCode : ExecWithin W combine v y 3 := by
      unfold combine
      ram_eval [y, left, right, hva, hvb, hvno, hvyes, hf₁, hf₂, hfits]
    refine ⟨y, (ExecWithin.branch_neg (fun g => hsmall (hg.1 g))
      (hs.seq (hv.seq hyCode))).mono (by decide), by simp [y, htotal], hvm, ?_⟩
    intro r hScratch hAddr hSame hNext hValue
    rw [show y.regs r = v.regs r by simp [y, Data.set_regs_of_ne, hValue, hNext, hSame],
      hframe r hAddr hNext]
    simp [s, Data.set_regs_of_ne, hSame, hAddr, hScratch]

/-- Fill the table and preserve every cell outside its allocated interval. -/
theorem exec {W start yes cap steps : ℕ} (x : Data 15) (hr : Registers x start yes cap steps)
    (hi : x.regs index = 0) (hy : yes ≤ 12)
    (haddr : Fits W (start + length cap steps)) (hword : Fits W (12 + 12 ^ steps)) :
    ∃ y, ExecWithin W code x y (18 * length cap steps + 2) ∧ Registers y start yes cap steps ∧
      (∀ j < length cap steps, y.mem (start + j) = entry yes cap j) ∧
      ∀ a, ¬(start ≤ a ∧ a < start + length cap steps) → y.mem a = x.mem a := by
  let N := length cap steps
  let P (i : ℕ) (y : Data 15) : Prop :=
    Registers y start yes cap steps ∧ (∀ j < i, y.mem (start + j) = entry yes cap j) ∧
      ∀ a, ¬(start ≤ a ∧ a < start + i) → y.mem a = x.mem a
  have hstep (y : Data 15) (hP : P (y.regs index) y) (h : y.regs index < N) :
      ∃ z, ExecWithin W step y z 16 ∧ P (y.regs index + 1) z ∧ z.regs index = y.regs index + 1 := by
    obtain ⟨hyr, hyread, hyframe⟩ := hP
    let i := y.regs index
    let c := i % (cap + 2)
    let d := start + i
    let a := (y.set dest d).set counter c
    have hdFit : Fits W d := haddr.of_le (by dsimp [d]; omega)
    have hcFit : Fits W c := haddr.of_le (by dsimp [c]; exact (Nat.mod_le _ _).trans (by omega))
    have ha : ExecWithin W position y a 2 := by
      unfold position
      ram_eval [a, i, c, d, hyr.start_eq, hyr.stride_eq, hcFit, hdFit]
    have har : Registers a start yes cap steps := by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hyr
      exact ⟨by simpa +decide [a] using h₁, by simpa +decide [a] using h₂,
        by simpa +decide [a] using h₃, by simpa +decide [a] using h₄,
        by simpa +decide [a] using h₅, by simpa +decide [a] using h₆, by simpa +decide [a] using h₇⟩
    obtain ⟨b, hb, hval, hmem, hframe⟩ := value_exec a har
      (by simp +decide [a]) h (by simp [a, c, i]) hy haddr hword hyread
    have hbi : b.regs index = i := by
      rw [hframe index (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp +decide [a, i]
    have hbd : b.regs dest = d := by
      rw [hframe dest (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp +decide [a]
    have hb1 : b.regs one = 1 := by
      rw [hframe one (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact har.one_eq
    let z := (b.write d (entry yes cap i)).set index (i + 1)
    have hiFit : Fits W (i + 1) := haddr.of_le (by omega)
    have hz : ExecWithin W finish b z 2 := by
      unfold finish
      ram_eval [z, d, hbi, hbd, hb1, hval, hiFit]
    have hzr : Registers z start yes cap steps := by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := har
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp +decide [z, hframe, h₁, h₂, h₃, h₄, h₅, h₆, h₇]
    have hzmem : z.mem = Function.update y.mem (start + i) (entry yes cap i) := by
      change Function.update b.mem _ _ = _
      rw [hmem]
      rfl
    obtain ⟨hzread, hzframe⟩ := prefix_write_step hyread hyframe hzmem
    exact ⟨z, ha.seq (hb.seq hz), ⟨hzr, hzread, hzframe⟩, by simp [z, i]⟩
  obtain ⟨y, he, hP, _⟩ := ExecWithin.loop_count (x := x) P (fun _ h => h.1.limit_eq)
    hstep (by omega) (by rw [hi]; exact ⟨hr, by simp, fun _ _ => rfl⟩)
  exact ⟨y, by simpa only [code, hi, Nat.sub_zero, Nat.mul_comm] using he, hP⟩

end Rubik.Flat.Ternary.TailTableRAM
