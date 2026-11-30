module

public import Rubik.Slotnet61DepthSelection
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Load one depth's trial-buffer header and initialize the working
registers for the checked greedy step. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores.DepthHeaders

open Cslib.WordRAM

def depthBank (r : Fin 35) : Fin 46 := Fin.castLE (by decide) r

abbrev cursor : Fin 46 := 35
abbrev limit : Fin 46 := 36
abbrev headers : Fin 46 := 37
abbrev ranks : Fin 46 := 38
abbrev alphabet : Fin 46 := 39
abbrev ceiling : Fin 46 := 40
abbrev one : Fin 46 := 41
abbrev two : Fin 46 := 42
abbrev three : Fin 46 := 43
abbrev four : Fin 46 := 44
abbrev addr : Fin 46 := 45

abbrev wb (r : Fin 17) : Fin 46 := depthBank (DepthSelection.weightsBank r)
abbrev mb (r : Fin 16) : Fin 46 := depthBank (DepthSelection.selectBank (ColumnSelectionRAM.selectBank r))

abbrev termBase : Fin 46 := wb ColumnTrialWeightsRAM.terms
abbrev selectorBase : Fin 46 := wb ColumnTrialWeightsRAM.selectors
abbrev weightCursor : Fin 46 := wb ColumnTrialWeightsRAM.cursor
abbrev weightLimit : Fin 46 := wb ColumnTrialWeightsRAM.limit
abbrev weightAlphabet : Fin 46 := wb ColumnTrialWeightsRAM.alphabet
abbrev weightOne : Fin 46 := wb ColumnTrialWeightsRAM.one
abbrev weightTwo : Fin 46 := wb ColumnTrialWeightsRAM.two
abbrev weightThree : Fin 46 := wb ColumnTrialWeightsRAM.three
abbrev weightFour : Fin 46 := wb ColumnTrialWeightsRAM.four
abbrev scanBase : Fin 46 := mb ColumnScoreMinRAM.source
abbrev scanTerms : Fin 46 := mb ColumnScoreMinRAM.limit
abbrev scanTrials : Fin 46 := mb ColumnScoreMinRAM.count
abbrev scanStride : Fin 46 := mb ColumnScoreMinRAM.stride
abbrev scanIndex : Fin 46 := mb ColumnScoreMinRAM.index
abbrev scanCost : Fin 46 := mb ColumnScoreMinRAM.cost
abbrev scanOne : Fin 46 := mb ColumnScoreMinRAM.one
abbrev scanFour : Fin 46 := mb ColumnScoreMinRAM.four
abbrev choiceAddr : Fin 46 := depthBank DepthSelection.choiceAddr

def code : Code .standard 46 := ram[
  addr ← three * cursor;
  addr ← headers + addr;
  termBase ← *addr;
  scanBase ← termBase;
  addr ← addr + one;
  selectorBase ← *addr;
  addr ← addr + one;
  scanTerms ← *addr;
  weightLimit ← scanTerms * alphabet;
  scanStride ← four * scanTerms;
  choiceAddr ← ranks + cursor;
  weightCursor ← #0;
  scanIndex ← #0;
  scanCost ← ceiling;
  weightAlphabet ← alphabet;
  scanTrials ← alphabet;
  weightOne ← one;
  weightTwo ← two;
  weightThree ← three;
  weightFour ← four;
  scanOne ← one;
  scanFour ← four ]

structure Registers (x : Data 46) (head choices q cap : ℕ) : Prop where
  headerBase : x.regs headers = head
  rankBase : x.regs ranks = choices
  alphabetSize : x.regs alphabet = q
  costCap : x.regs ceiling = cap
  constOne : x.regs one = 1
  constTwo : x.regs two = 2
  constThree : x.regs three = 3
  constFour : x.regs four = 4

structure Ready (x : Data 46) (src sel n q cap dst : ℕ) : Prop where
  weights : ColumnTrialWeightsRAM.Registers ((x.comap depthBank).comap DepthSelection.weightsBank) src sel (n * q) q
  weightStart : x.regs weightCursor = 0
  scan : ColumnScoreMinRAM.Registers (((x.comap depthBank).comap DepthSelection.selectBank).comap
    ColumnSelectionRAM.selectBank) n q
  scanStart : x.regs scanIndex = 0
  scanSource : x.regs scanBase = src
  scanCeiling : x.regs scanCost = cap
  saveRank : x.regs choiceAddr = dst

theorem exec {W head choices q cap j src sel n : ℕ} (x : Data 46)
    (hr : Registers x head choices q cap) (hc : x.regs cursor = j)
    (hsrc : x.mem (head + 3 * j) = src) (hsel : x.mem (head + 3 * j + 1) = sel)
    (hlen : x.mem (head + 3 * j + 2) = n)
    (ha : Fits W (head + 3 * j + 2)) (haddr : Fits W (choices + j))
    (hcount : Fits W (n * q)) (hstride : Fits W (4 * n)) :
    ∃ y, ExecWithin W code x y 22 ∧ y.mem = x.mem ∧
      Ready y src sel n q cap (choices + j) ∧ Registers y head choices q cap ∧
      y.regs cursor = j ∧ y.regs limit = x.regs limit := by
  let h := head + 3 * j
  let d := choices + j
  let y := (x.set addr (3 * j)).set addr h |>.set termBase src |>.set scanBase src
    |>.set addr (h + 1) |>.set selectorBase sel |>.set addr (h + 2) |>.set scanTerms n
    |>.set weightLimit (n * q) |>.set scanStride (4 * n) |>.set choiceAddr d
    |>.set weightCursor 0 |>.set scanIndex 0 |>.set scanCost cap |>.set weightAlphabet q
    |>.set scanTrials q |>.set weightOne 1 |>.set weightTwo 2 |>.set weightThree 3
    |>.set weightFour 4 |>.set scanOne 1 |>.set scanFour 4
  obtain ⟨hh, hd, hq, hcap, h₁, h₂, h₃, h₄⟩ := hr
  have hf₀ : Fits W (3 * j) := ha.of_le (by omega)
  have hf₁ : Fits W h := ha.of_le (by dsimp [h]; omega)
  have hf₂ : Fits W (h + 1) := ha.of_le (by dsimp [h]; omega)
  have e : ExecWithin W code x y 22 := by
    have heq : h + 1 + 1 = h + 2 := by omega
    unfold code
    ram_eval [y, h, d, hc, hh, hd, hq, hcap, h₁, h₂, h₃, h₄, hsrc, hsel, hlen,
      hf₀, hf₁, hf₂, ha, haddr, hcount, hstride, heq, fits_zero W]
  have ready : Ready y src sel n q cap d := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp +decide [y, Data.comap, depthBank, DepthSelection.weightsBank,
        DepthSelection.selectBank, ColumnSelectionRAM.selectBank, ColumnScoreMinRAM.bank]
  have hregister (r : Fin 46) (h : 35 ≤ r.val) (ha : r ≠ addr) : y.regs r = x.regs r := by
    have hne (i : Fin 35) : r ≠ depthBank i := by
      intro he
      have hh := congrArg Fin.val he
      change r.val = i.val at hh
      have hi := i.isLt
      omega
    simp only [y, Data.set_regs, Function.update_of_ne ha, Function.update_of_ne (hne _)]
  have keep : Registers y head choices q cap :=
    ⟨(hregister _ (by decide) (by decide)).trans hh, (hregister _ (by decide) (by decide)).trans hd,
      (hregister _ (by decide) (by decide)).trans hq, (hregister _ (by decide) (by decide)).trans hcap,
      (hregister _ (by decide) (by decide)).trans h₁, (hregister _ (by decide) (by decide)).trans h₂,
      (hregister _ (by decide) (by decide)).trans h₃, (hregister _ (by decide) (by decide)).trans h₄⟩
  exact ⟨y, e, rfl, ready, keep, (hregister _ (by decide) (by decide)).trans hc,
    hregister _ (by decide) (by decide)⟩

end Rubik.Cube.Slotnet61.IntegerScores.DepthHeaders
