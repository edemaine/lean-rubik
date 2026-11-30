module

public import Rubik.ColumnTurnsRAM
public import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! A column padding pass emits one turn at every active depth outside the strip. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.PaddingRAM

open Cslib.WordRAM

abbrev cursor : Fin 10 := 0
abbrev limit : Fin 10 := 1
abbrev width : Fin 10 := 2
abbrev strip : Fin 10 := 3
abbrev tag : Fin 10 := 4
abbrev dest : Fin 10 := 5
abbrev one : Fin 10 := 6
abbrev stride : Fin 10 := 7
abbrev group : Fin 10 := 8
abbrev value : Fin 10 := 9

def emit : Code .standard 10 := ram[
  value ← cursor + one;
  value ← stride * value;
  value ← value + tag;
  *dest ← value;
  dest ← dest + one ]

def pick : Code .standard 10 := .branch (.eq group strip) (.op (.copy dest dest)) emit

def step : Code .standard 10 :=
  .seq (ram[group ← cursor / width]) (.seq pick (ram[cursor ← cursor + one]))

def code : Code .standard 10 := .loop (.lt cursor limit) step

def words (n W k t : ℕ) : List ℕ :=
  ((List.range n).filter fun j => decide (j / W ≠ k)).map fun j => 18 * (j + 1) + t

theorem words_length_le (n W k t : ℕ) : (words n W k t).length ≤ n := by
  simpa only [words, List.length_map, List.length_range] using
    List.length_filter_le (fun j => decide (j / W ≠ k)) (List.range n)

private theorem words_succ (j W k t : ℕ) :
    words (j + 1) W k t = words j W k t ++ (if j / W = k then [] else [18 * (j + 1) + t]) := by
  by_cases h : j / W = k <;> simp [words, List.range_succ, h]

structure Registers (x : Data 10) (d W k t : ℕ) : Prop where
  count : x.regs limit = d
  stripWidth : x.regs width = W
  stripIndex : x.regs strip = k
  turnTag : x.regs tag = t
  constOne : x.regs one = 1
  constStride : x.regs stride = 18

/-- Append the padding words in increasing depth order. -/
theorem exec {w d W k t out : ℕ} (x : Data 10) (hr : Registers x d W k t)
    (hc : x.regs cursor = 0) (hd : x.regs dest = out) (ht : t < 18)
    (hspace : Fits w (out + d)) (hval : Fits w (18 * (d + 1))) :
    ∃ y, ExecWithin w code x y (11 * d + 2) ∧
      Block.HoldsList out (words d W k t) y.mem ∧ y.regs dest = out + (words d W k t).length ∧
      ∀ a, a < out ∨ out + (words d W k t).length ≤ a → y.mem a = x.mem a := by
  let P (j : ℕ) (y : Data 10) : Prop :=
    Registers y d W k t ∧ y.regs dest = out + (words j W k t).length ∧
    Block.HoldsList out (words j W k t) y.mem ∧
    ∀ a, a < out ∨ out + (words j W k t).length ≤ a → y.mem a = x.mem a
  have hb (y : Data 10) (hy : P (y.regs cursor) y) (hj : y.regs cursor < d) :
      ∃ z, ExecWithin w step y z 9 ∧ P (y.regs cursor + 1) z ∧ z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨hyr, hyout, hywords, hyframe⟩ := hy
    let j := y.regs cursor
    let dst := out + (words j W k t).length
    let a := y.set group (j / W)
    have ha : ExecWithin w (ram[group ← cursor / width]) y a 1 := by
      have hf : Fits w (j / W) := hspace.of_le ((Nat.div_le_self ..).trans (by omega))
      ram_eval [a, j, hyr.stripWidth, hf]
    have haReg : Registers a d W k t := by
      obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := hyr
      constructor <;> simp +decide [a, h₀, h₁, h₂, h₃, h₄, h₅]
    have hac : a.regs cursor = j := by simp +decide [a, j]
    have hao : a.regs dest = dst := by simpa +decide [a] using hyout
    have hp : ∃ b, ExecWithin w pick a b 7 ∧ P (j + 1) b ∧ b.regs cursor = j := by
      have hg : a.regs group = j / W := by simp [a]
      by_cases he : j / W = k
      · have hs : (Cond.eq group strip).Holds a := by simp [Cond.Holds, hg, haReg.stripIndex, he]
        have hsame : a.set dest (a.regs dest) = a := by cases a; simp [Data.set]
        have hcopy : ExecWithin (B := .standard) w (.op (.copy dest dest)) a a 1 := by
          simpa only [hsame] using (ExecWithin.copy (B := .standard) (w := w) (x := a) (d := dest) (s := dest))
        refine ⟨a, (ExecWithin.branch_pos hs hcopy).mono (by decide), ⟨haReg, ?_, ?_, ?_⟩, hac⟩
        · simpa only [words_succ, ite_eq_left he, List.append_nil] using hao
        · change Block.HoldsList out (words (j + 1) W k t) y.mem
          rw [words_succ, ite_eq_left he, List.append_nil]
          exact hywords
        · change ∀ p, p < out ∨ out + (words (j + 1) W k t).length ≤ p → y.mem p = x.mem p
          rw [words_succ, ite_eq_left he, List.append_nil]
          exact hyframe
      · have hs : ¬(Cond.eq group strip).Holds a := by simp [Cond.Holds, hg, haReg.stripIndex, he]
        let v := 18 * (j + 1) + t
        let b := (a.set value (j + 1)).set value (18 * (j + 1)) |>.set value v |>.write dst v |>.set dest (dst + 1)
        have hlen := words_length_le j W k t
        have hdst : Fits w (dst + 1) := hspace.of_le (by dsimp [dst]; omega)
        have hjFit : Fits w (j + 1) := hspace.of_le (by omega)
        have hv : Fits w v := hval.of_le (by dsimp [v]; omega)
        have hv' : Fits w (18 * (j + 1)) := hv.of_le (Nat.le_add_right ..)
        have hrun : ExecWithin w emit a b 5 := by
          unfold emit
          ram_eval [b, v, hac, hao, haReg.constOne, haReg.constStride, haReg.turnTag, hdst, hjFit, hv, hv']
        have hbReg : Registers b d W k t := by
          obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := haReg
          constructor <;> simp +decide [b, h₀, h₁, h₂, h₃, h₄, h₅]
        have hword : words (j + 1) W k t = words j W k t ++ [v] := by rw [words_succ, ite_eq_right he]
        refine ⟨b, (ExecWithin.branch_neg hs hrun).mono (by decide), ⟨hbReg, ?_, ?_, ?_⟩, ?_⟩
        · simp only [b, Data.set_regs, Function.update_self, hword, List.length_append, List.length_singleton, dst,
            Nat.add_assoc]
        · rw [hword]
          exact hywords.append_one v
        · intro p hp
          simp only [hword, List.length_append, List.length_singleton] at hp
          have hd' : p ≠ dst := by dsimp [dst]; omega
          change Function.update y.mem dst v p = x.mem p
          rw [Function.update_of_ne hd']
          exact hyframe p (hp.imp id ((Nat.add_le_add_left (Nat.le_succ (words j W k t).length) out).trans ·))
        · simpa +decide [b] using hac
    obtain ⟨b, hb, ⟨hbr, hbo, hbw, hbf⟩, hbc⟩ := hp
    let z := b.set cursor (j + 1)
    have hz : ExecWithin w (ram[cursor ← cursor + one]) b z 1 := by
      have hjFit : Fits w (j + 1) := hspace.of_le (by omega)
      ram_eval [z, hbc, hbr.constOne, hjFit]
    have hzr : Registers z d W k t := by
      obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := hbr
      constructor <;> simp +decide [z, h₀, h₁, h₂, h₃, h₄, h₅]
    exact ⟨z, ha.seq (hb.seq hz), ⟨hzr, by simpa +decide [z] using hbo, hbw, hbf⟩, by simp [z, j]⟩
  have hx : P (x.regs cursor) x := ⟨hr, by simp [hc, words, hd], by simp [hc, words, Block.holdsList_nil],
    fun _ _ => rfl⟩
  obtain ⟨y, hy, ⟨_, hyout, hyw, hyf⟩, _⟩ := ExecWithin.loop_count P (fun _ h => h.1.count) hb (by omega) hx
  exact ⟨y, by simpa [code, hc, Nat.mul_comm] using hy, hyw, hyout, hyf⟩

end Rubik.Cube.Slotnet61.PaddingRAM
