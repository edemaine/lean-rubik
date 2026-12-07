module

public import Rubik.Slotnet61SelectorLayout
public import Rubik.RAMDescriptorWriter
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Convert the extent of a depth's incidence stream to the selector
parameters, and write its three-word header for the greedy sweep. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.DepthHeaderSetup

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass

abbrev incBase : Fin 18 := 0
abbrev incEnd : Fin 18 := 1
abbrev letterCount : Fin 18 := 2
abbrev depth : Fin 18 := 3
abbrev termWords : Fin 18 := 4
abbrev selectorWords : Fin 18 := 5
abbrev terms : Fin 18 := 6
abbrev selectors : Fin 18 := 7
abbrev originReg : Fin 18 := 8
abbrev one : Fin 18 := 9
abbrev three : Fin 18 := 10
abbrev four : Fin 18 := 11
abbrev count : Fin 18 := 12
abbrev termAddr : Fin 18 := 13
abbrev selectorAddr : Fin 18 := 14
abbrev dest : Fin 18 := 15

def countCode : Code .standard 18 := ram[
  count ← incEnd - incBase;
  count ← count / four;
  count ← count * letterCount ]

def affine (target base step : Fin 18) : Code .standard 18 :=
  ram[target ← depth * step; target ← base + target]

def addressCode : Code .standard 18 :=
  .seq (affine termAddr terms termWords)
    (.seq (affine selectorAddr selectors selectorWords) (affine dest originReg three))

def fields : List (Fin 18) := [termAddr, selectorAddr, count]

def code : Code .standard 18 := .seq countCode (.seq addressCode (RAMDescriptorWriter.store dest one fields))

structure Inputs (x : Data 18) (origin m j base n : ℕ) : Prop where
  fromInc : x.regs incBase = base
  toInc : x.regs incEnd = base + 4 * n
  alphabet : x.regs letterCount = letters
  row : x.regs depth = j
  termStride : x.regs termWords = 4 * depthCapacity m
  selectorStride : x.regs selectorWords = 2 * depthCapacity m
  termStart : x.regs terms = DepthPass.termStart origin m
  selectorStart : x.regs selectors = DepthPass.selectorStart origin m
  base : x.regs originReg = origin
  c1 : x.regs one = 1
  c3 : x.regs three = 3
  c4 : x.regs four = 4

def termBase (origin m j : ℕ) := termStart origin m + j * (4 * depthCapacity m)

def selectorBase (origin m j : ℕ) := selectorStart origin m + j * (2 * depthCapacity m)

private theorem count_exec {w origin m j base n : ℕ} (x : Data 18) (h : Inputs x origin m j base n)
    (hn : Fits w (4 * n)) (hc : Fits w (n * letters)) :
    ExecWithin w countCode x (x.set count (n * letters)) 3 := by
  have he : base + 4 * n - base = 4 * n := Nat.add_sub_cancel_left ..
  have hd : (4 * n) / 4 = n := by omega
  have hf : Fits w n := hn.of_le (by omega)
  unfold countCode
  ram_eval [h.toInc, h.fromInc, h.c4, h.alphabet, he, hd, hn, hf, hc, Data.set_set]

private theorem affine_exec {w j n s : ℕ} (x : Data 18) (target base step : Fin 18)
    (hne : base ≠ target) (hj : x.regs depth = j) (hn : x.regs base = n) (hs : x.regs step = s)
    (hf : Fits w (n + j * s)) :
    ExecWithin w (affine target base step) x (x.set target (n + j * s)) 2 := by
  have he := hf.of_le (show j * s ≤ n + j * s from Nat.le_add_left ..)
  unfold affine
  ram_eval [hne, hj, hn, hs, he, hf, Data.set_set]

private theorem address_exec {w origin m j base n : ℕ} (x : Data 18) (h : Inputs x origin m j base n)
    (ht : Fits w (termBase origin m j)) (hs : Fits w (selectorBase origin m j))
    (hd : Fits w (origin + 3 * j)) :
    let t := termBase origin m j
    let s := selectorBase origin m j
    let p := origin + 3 * j
    ExecWithin w addressCode x (((x.set termAddr t).set selectorAddr s).set dest p) 6 := by
  intro t s p
  let a := x.set termAddr t
  let b := a.set selectorAddr s
  have ha : ExecWithin w (affine termAddr terms termWords) x a 2 :=
    affine_exec x _ _ _ (by decide) h.row h.termStart h.termStride ht
  have hb : ExecWithin w (affine selectorAddr selectors selectorWords) a b 2 :=
    affine_exec a _ _ _ (by decide) (by simpa +decide [a] using h.row)
      (by simpa +decide [a] using h.selectorStart) (by simpa +decide [a] using h.selectorStride) hs
  have hc : ExecWithin w (affine dest originReg three) b (b.set dest p) 2 := by
    have hf : Fits w (origin + j * 3) := by rwa [Nat.mul_comm j]
    have ht := affine_exec b dest originReg three (by decide) (by simpa +decide [b, a] using h.row)
      (by simpa +decide [b, a] using h.base) (by simpa +decide [b, a] using h.c3) hf
    simpa only [p, Nat.mul_comm j] using ht
  exact ha.seq (hb.seq hc)

/-- Emit a depth header in 16 instructions. The computed pointers and term
count can be passed directly to the generator of the trial headers. -/
theorem exec {w origin m j base n : ℕ} (x : Data 18) (h : Inputs x origin m j base n)
    (hn : Fits w (4 * n)) (hc : Fits w (n * letters)) (ht : Fits w (termBase origin m j))
    (hs : Fits w (selectorBase origin m j)) (hd : Fits w (origin + 3 * j + 3)) :
    ∃ y, ExecWithin w code x y 16 ∧ y.regs count = n * letters ∧
      y.regs termAddr = termBase origin m j ∧ y.regs selectorAddr = selectorBase origin m j ∧
      Block.HoldsList (origin + 3 * j) [termBase origin m j, selectorBase origin m j, n * letters] y.mem ∧
      ∀ a, a < origin + 3 * j ∨ origin + 3 * j + 3 ≤ a → y.mem a = x.mem a := by
  let s := x.set count (n * letters)
  have ha : ExecWithin w countCode x s 3 := count_exec x h hn hc
  have hr : Inputs s origin m j base n := by
    cases h
    constructor <;> assumption
  let t := (((s.set termAddr (termBase origin m j)).set selectorAddr (selectorBase origin m j)).set dest (origin + 3 * j))
  have hb : ExecWithin w addressCode s t 6 := address_exec s hr ht hs (hd.of_le (Nat.le_add_right ..))
  have h₁ : t.regs one = 1 := by simpa +decide [t, s] using h.c1
  have h₂ : t.regs termAddr = termBase origin m j := by simp +decide [t]
  have h₃ : t.regs selectorAddr = selectorBase origin m j := by simp +decide [t]
  have h₄ : t.regs count = n * letters := by simp +decide [t, s]
  obtain ⟨y, hy, _, hym, hyf, hyr⟩ := RAMDescriptorWriter.store_exec dest one t fields
    (Data.set_regs_self ..) h₁ (by decide) (by decide) hd
  refine ⟨y, ha.seq (hb.seq hy), (hyr _ (by decide)).trans h₄, (hyr _ (by decide)).trans h₂,
    (hyr _ (by decide)).trans h₃, ?_, hyf⟩
  simpa only [fields, List.map_cons, List.map_nil, h₂, h₃, h₄] using hym

structure InputsFor (x : Data 18) (cap : ℕ) (origin m j base n : ℕ) : Prop where
  fromInc : x.regs incBase = base
  toInc : x.regs incEnd = base + 4 * n
  alphabet : x.regs letterCount = letters
  row : x.regs depth = j
  termStride : x.regs termWords = 4 * cap
  selectorStride : x.regs selectorWords = 2 * cap
  termStart : x.regs terms = (DepthPass.selectorStart origin m + m * (2 * cap))
  selectorStart : x.regs selectors = DepthPass.selectorStart origin m
  base : x.regs originReg = origin
  c1 : x.regs one = 1
  c3 : x.regs three = 3
  c4 : x.regs four = 4

def termBaseFor (cap origin m j : ℕ) := selectorStart origin m + m * (2 * cap) + j * (4 * cap)

def selectorBaseFor (cap origin m j : ℕ) := selectorStart origin m + j * (2 * cap)

private theorem count_execFor {w cap origin m j base n : ℕ} (x : Data 18) (h : InputsFor x cap origin m j base n)
    (hn : Fits w (4 * n)) (hc : Fits w (n * letters)) :
    ExecWithin w countCode x (x.set count (n * letters)) 3 := by
  have he : base + 4 * n - base = 4 * n := Nat.add_sub_cancel_left ..
  have hd : (4 * n) / 4 = n := by omega
  have hf : Fits w n := hn.of_le (by omega)
  unfold countCode
  ram_eval [h.toInc, h.fromInc, h.c4, h.alphabet, he, hd, hn, hf, hc, Data.set_set]

private theorem address_execFor {w cap origin m j base n : ℕ} (x : Data 18) (h : InputsFor x cap origin m j base n)
    (ht : Fits w (termBaseFor cap origin m j)) (hs : Fits w (selectorBaseFor cap origin m j))
    (hd : Fits w (origin + 3 * j)) :
    let t := termBaseFor cap origin m j
    let s := selectorBaseFor cap origin m j
    let p := origin + 3 * j
    ExecWithin w addressCode x (((x.set termAddr t).set selectorAddr s).set dest p) 6 := by
  intro t s p
  let a := x.set termAddr t
  let b := a.set selectorAddr s
  have ha : ExecWithin w (affine termAddr terms termWords) x a 2 :=
    affine_exec x _ _ _ (by decide) h.row h.termStart h.termStride ht
  have hb : ExecWithin w (affine selectorAddr selectors selectorWords) a b 2 :=
    affine_exec a _ _ _ (by decide) (by simpa +decide [a] using h.row)
      (by simpa +decide [a] using h.selectorStart) (by simpa +decide [a] using h.selectorStride) hs
  have hc : ExecWithin w (affine dest originReg three) b (b.set dest p) 2 := by
    have hf : Fits w (origin + j * 3) := by rwa [Nat.mul_comm j]
    have ht := affine_exec b dest originReg three (by decide) (by simpa +decide [b, a] using h.row)
      (by simpa +decide [b, a] using h.base) (by simpa +decide [b, a] using h.c3) hf
    simpa only [p, Nat.mul_comm j] using ht
  exact ha.seq (hb.seq hc)

/-- Emit a depth header in 16 instructions. The computed pointers and term
count can be passed directly to the generator of the trial headers. -/
theorem execFor {w cap origin m j base n : ℕ} (x : Data 18) (h : InputsFor x cap origin m j base n)
    (hn : Fits w (4 * n)) (hc : Fits w (n * letters)) (ht : Fits w (termBaseFor cap origin m j))
    (hs : Fits w (selectorBaseFor cap origin m j)) (hd : Fits w (origin + 3 * j + 3)) :
    ∃ y, ExecWithin w code x y 16 ∧ y.regs count = n * letters ∧
      y.regs termAddr = termBaseFor cap origin m j ∧ y.regs selectorAddr = selectorBaseFor cap origin m j ∧
      Block.HoldsList (origin + 3 * j) [termBaseFor cap origin m j, selectorBaseFor cap origin m j, n * letters] y.mem ∧
      ∀ a, a < origin + 3 * j ∨ origin + 3 * j + 3 ≤ a → y.mem a = x.mem a := by
  let s := x.set count (n * letters)
  have ha : ExecWithin w countCode x s 3 := count_execFor x h hn hc
  have hr : InputsFor s cap origin m j base n := by
    cases h
    constructor <;> assumption
  let t := (((s.set termAddr (termBaseFor cap origin m j)).set selectorAddr (selectorBaseFor cap origin m j)).set dest (origin + 3 * j))
  have hb : ExecWithin w addressCode s t 6 := address_execFor s hr ht hs (hd.of_le (Nat.le_add_right ..))
  have h₁ : t.regs one = 1 := by simpa +decide [t, s] using h.c1
  have h₂ : t.regs termAddr = termBaseFor cap origin m j := by simp +decide [t]
  have h₃ : t.regs selectorAddr = selectorBaseFor cap origin m j := by simp +decide [t]
  have h₄ : t.regs count = n * letters := by simp +decide [t, s]
  obtain ⟨y, hy, _, hym, hyf, hyr⟩ := RAMDescriptorWriter.store_exec dest one t fields
    (Data.set_regs_self ..) h₁ (by decide) (by decide) hd
  refine ⟨y, ha.seq (hb.seq hy), (hyr _ (by decide)).trans h₄, (hyr _ (by decide)).trans h₂,
    (hyr _ (by decide)).trans h₃, ?_, hyf⟩
  simpa only [fields, List.map_cons, List.map_nil, h₂, h₃, h₄] using hym

end Rubik.Cube.Slotnet61.DepthHeaderSetup
