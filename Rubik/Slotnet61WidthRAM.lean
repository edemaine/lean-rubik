module

public import Rubik.Slotnet61Asymptotics
public import CslibFrontier.Algorithms.WordRAM.NatLog
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Compute the asymptotic width from the input side length using two
charged binary logarithm calls and a fixed number of arithmetic operations. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.WidthRAM

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM

def bank (i : Fin 4) : Fin 5 := Fin.castLE (by decide) i

abbrev arg : Fin 5 := bank NatLog.arg
abbrev output : Fin 5 := bank NatLog.result
abbrev one : Fin 5 := bank NatLog.one
abbrev two : Fin 5 := bank NatLog.two
abbrev firstLog : Fin 5 := 4

def between : Code .standard 5 := ram[firstLog ← output; arg ← output + one]
def doubleLog : Code .standard 5 := ram[arg ← output + one; arg ← arg * two]
def finishFor (block : ℕ) : Code .standard 5 := .branch (.lt firstLog arg)
  (ram[output ← #0])
  (ram[output ← firstLog - arg; arg ← #block; output ← output / arg])

def codeFor (block : ℕ) : Code .standard 5 := .seq (NatLog.program.rename bank)
  (.seq between (.seq (NatLog.program.rename bank) (.seq doubleLog (finishFor block))))

theorem execFor {W n block : ℕ} (x : Data 5) (hx : x.regs arg = n)
    (hfit : Fits W (max block (2 * (n + 2)))) :
    ∃ y, ExecWithin W (codeFor block) x y (4 * n.log2 + 4 * (n.log2 + 1).log2 + 20) ∧
      y.regs output = integerWidthUnitFor block n ∧ y.mem = x.mem := by
  let l := n.log2
  let k := (l + 1).log2
  have hL : n.log2 ≤ n := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self _ _
  have hK : (l + 1).log2 ≤ l + 1 := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self _ _
  have hs (i : ℕ) (hi : i ≤ 2 * (n + 2)) : Fits W i := hfit.of_le (hi.trans (le_max_right _ _))
  have htwo : Fits W 2 := hs 2 (by omega)
  have hb : Function.Injective bank := Fin.castLE_injective (by decide)
  obtain ⟨s, he₁, hsout, hsm, hsone, _⟩ := NatLog.exec_rename bank hb x htwo
    (by rw [hx]; exact hs n (by omega))
    (by rw [hx, ← Nat.log2_eq_log_two]; exact hs (l + 1) (by omega))
  rw [hx, ← Nat.log2_eq_log_two] at he₁ hsout
  have hlFit : Fits W (l + 1) := hs _ (by omega)
  let t := (s.set firstLog l).set arg (l + 1)
  have he₂ : ExecWithin W between s t 2 := by
    unfold between
    ram_eval [t, l, hsout, hsone, hlFit]
  have htarg : t.regs arg = l + 1 := by simp [t]
  obtain ⟨u, he₃, ⟨huout, hum, huone, hutwo⟩, hframe⟩ := ExecWithin.rename_post hb
    (NatLog.exec (t.comap bank) htwo (by exact htarg ▸ hlFit)
      (by change Fits W (Nat.log 2 (t.regs arg) + 1)
          rw [htarg, ← Nat.log2_eq_log_two]
          exact hs (k + 1) (by omega)))
  change u.regs output = Nat.log 2 (t.regs arg) at huout
  change ExecWithin W (NatLog.program.rename bank) t u (4 * Nat.log 2 (t.regs arg) + 5) at he₃
  rw [htarg, ← Nat.log2_eq_log_two] at huout he₃
  have hul : u.regs firstLog = l := by
    rw [hframe firstLog (fun i hi => by
      have hh := congrArg Fin.val hi
      change i.val = 4 at hh
      omega)]
    simp +decide [t, bank]
  have hu1 : u.regs one = 1 := huone
  have hu2 : u.regs two = 2 := hutwo
  have hd₁ : Fits W (k + 1) := hs _ (by omega)
  have hd₂ : Fits W (2 * (k + 1)) := hs _ (by omega)
  let v := (u.set arg (k + 1)).set arg (2 * (k + 1))
  have he₄ : ExecWithin W doubleLog u v 2 := by
    have hm : (k + 1) * 2 = 2 * (k + 1) := Nat.mul_comm _ _
    unfold doubleLog
    ram_eval [v, k, huout, hu1, hu2, hm, hd₁, hd₂]
  have hvarg : v.regs arg = 2 * (k + 1) := by simp [v]
  have hvl : v.regs firstLog = l := by simpa +decide [v, bank] using hul
  have hfin : ∃ y, ExecWithin W (finishFor block) v y 5 ∧
      y.regs output = (l - 2 * (k + 1)) / block ∧ y.mem = v.mem := by
    by_cases h : l < 2 * (k + 1)
    · let y := v.set output 0
      have hg : (Cond.lt firstLog arg).Holds v := by simpa only [Cond.holds_lt, hvl, hvarg] using h
      have he : ExecWithin W (ram[output ← #0] : Code .standard 5) v y 1 := ExecWithin.const (fits_zero W)
      refine ⟨y, (ExecWithin.branch_pos hg he).mono (by decide), ?_, rfl⟩
      simp [y, Nat.sub_eq_zero_of_le h.le]
    · let d := l - 2 * (k + 1)
      let y := (v.set output d).set arg block |>.set output (d / block)
      have hg : ¬(Cond.lt firstLog arg).Holds v := by simpa only [Cond.holds_lt, hvl, hvarg] using h
      have hd : Fits W d := hs _ (by dsimp [d]; omega)
      have hn : Fits W (d / block) := hd.of_le (Nat.div_le_self _ _)
      have hblock : Fits W block := hfit.of_le (le_max_left _ _)
      have he : ExecWithin W (ram[output ← firstLog - arg; arg ← #block; output ← output / arg]
          : Code .standard 5) v y 3 := by
        ram_eval [y, hvl, hvarg, d, hd, hn, hblock]
      exact ⟨y, ExecWithin.branch_neg hg he, by simp [y, d], rfl⟩
  obtain ⟨y, he₅, hyo, hym⟩ := hfin
  have htime : (4 * l + 5) + (2 + ((4 * k + 5) + (2 + 5))) ≤ 4 * l + 4 * k + 20 := by omega
  exact ⟨y, (he₁.seq (he₂.seq (he₃.seq (he₄.seq he₅)))).mono htime,
    hyo, hym.trans (hum.trans hsm)⟩

def finish : Code .standard 5 := finishFor 176

def code : Code .standard 5 := codeFor 176

theorem exec {W n : ℕ} (x : Data 5) (hx : x.regs arg = n)
    (hfit : Fits W (max 176 (2 * (n + 2)))) :
    ∃ y, ExecWithin W code x y (4 * n.log2 + 4 * (n.log2 + 1).log2 + 20) ∧
      y.regs output = integerWidthUnit n ∧ y.mem = x.mem :=
  execFor x hx hfit

end Rubik.Cube.Slotnet61.WidthRAM
