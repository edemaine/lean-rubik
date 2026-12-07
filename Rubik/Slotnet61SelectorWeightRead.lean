module

public import Rubik.Slotnet61CacheSetup
public import Rubik.Slotnet61SelectorRanks
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Recover a block's score and unset factor from the generated stage table. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.SelectorIncidence

open Cslib.WordRAM IntegerScores

abbrev rankBank (r : Fin 47) : Fin 54 := Fin.castAdd 7 r
abbrev headerBank (r : Fin 43) : Fin 54 := rankBank (SelectorRanks.bank r)

abbrev height : Fin 54 := 47
abbrev weights : Fin 54 := 48
abbrev stride : Fin 54 := 49
abbrev start : Fin 54 := 50
abbrev address : Fin 54 := 51
abbrev source : Fin 54 := 52
abbrev stop : Fin 54 := 53

abbrev stage := headerBank SelectorHeaderWriter.stage
abbrev first := headerBank SelectorHeaderWriter.first
abbrev column := headerBank SelectorHeaderWriter.column
abbrev one := headerBank SelectorHeaderWriter.one
abbrev two := headerBank SelectorHeaderWriter.two
abbrev zero := headerBank SelectorHeaderWriter.zero
abbrev unsetWord := headerBank SelectorHeaderWriter.unsetWord
abbrev score := headerBank SelectorHeaderWriter.score
abbrev rankCursor := rankBank SelectorRanks.cursor

def startBlock : Code .standard 54 := ram[
  start ← stage * stride;
  start ← weights + start;
  address ← start + two;
  unsetWord ← *address ]

def readHeight : Code .standard 54 := ram[
  address ← height * two;
  address ← start + address;
  address ← address + one;
  score ← *address;
  rankCursor ← zero ]

def read : Code .standard 54 := .seq startBlock readHeight

private theorem start_exec {w m base : ℕ} (i : Fin 61) (x : Data 54)
    (hi : x.regs stage = i.val) (hb : x.regs weights = base) (hs : x.regs stride = 2 * (m + 1))
    (h₂ : x.regs two = 2) (hf : Fits w (CacheSetup.weightBase m base i + 2))
    (hm : x.mem (CacheSetup.weightBase m base i + 2) = unset i) :
    let p := CacheSetup.weightBase m base i
    ExecWithin w startBlock x (((x.set start p).set address (p + 2)).set unsetWord (unset i)) 4 := by
  intro p
  have hk := hf.of_le (show i.val * (2 * (m + 1)) ≤ p + 2 from
    (Nat.le_add_left ..).trans (Nat.le_add_right ..))
  have hp := hf.of_le (show p ≤ p + 2 by omega)
  unfold startBlock
  change Fits w (base + i.val * (2 * (m + 1)) + 2) at hf
  change Fits w (base + i.val * (2 * (m + 1))) at hp
  change x.mem (base + i.val * (2 * (m + 1)) + 2) = unset i at hm
  ram_eval [hi, hb, hs, h₂, hf, hk, hp, hm, p, CacheSetup.weightBase, Data.set_set]

private theorem height_exec {w p k value : ℕ} (x : Data 54) (hp : x.regs start = p)
    (hk : x.regs height = k) (h₁ : x.regs one = 1) (h₂ : x.regs two = 2)
    (h₀ : x.regs zero = 0) (hf : Fits w (p + 2 * k + 1)) (hm : x.mem (p + 2 * k + 1) = value) :
    ExecWithin w readHeight x (((x.set address (p + 2 * k + 1)).set score value).set rankCursor 0) 5 := by
  have he : k * 2 = 2 * k := Nat.mul_comm ..
  have hfit₁ : Fits w (2 * k) := hf.of_le (by omega)
  have hfit₂ : Fits w (p + 2 * k) := hf.of_le (by omega)
  unfold readHeight
  ram_eval [hp, hk, h₁, h₂, h₀, hf, hm, he, hfit₁, hfit₂, Data.set_set]

/-- Two reads provide the exact inputs required by the constant-time header
writer. The rank loop starts at the beginning of its fixed table. -/
theorem read_exec {w m u b k : ℕ} (i : Fin 61) (x : Data 54)
    (hi : x.regs stage = i.val) (hb : x.regs weights = b) (hs : x.regs stride = 2 * (m + 1))
    (hh : x.regs height = k) (h₀ : x.regs zero = 0) (h₁ : x.regs one = 1) (h₂ : x.regs two = 2)
    (hf : Fits w (CacheSetup.weightBase m b i + 2 * k + 1))
    (hpos : 0 < k) (hlim : k ≤ tableHeight m u i)
    (hm : ∀ j ≤ tableHeight m u i, x.mem (CacheSetup.weightBase m b i + 2 * j) = unset i ^ j ∧
      x.mem (CacheSetup.weightBase m b i + 2 * j + 1) = weight (11440 * u) j (substripLimit i u)) :
    ∃ y, ExecWithin w read x y 9 ∧ y.mem = x.mem ∧
      y.regs unsetWord = unset i ∧ y.regs score = weight (11440 * u) k (substripLimit i u) ∧
      y.regs rankCursor = 0 ∧
      ∀ r, r ≠ start → r ≠ address → r ≠ unsetWord → r ≠ score → r ≠ rankCursor → y.regs r = x.regs r := by
  let p := CacheSetup.weightBase m b i
  let value := weight (11440 * u) k (substripLimit i u)
  let a := ((x.set start p).set address (p + 2)).set unsetWord (unset i)
  let y := ((a.set address (p + 2 * k + 1)).set score value).set rankCursor 0
  have hh' : Fits w (p + 2) := hf.of_le (by omega)
  have hm' : x.mem (p + 2) = unset i := by
    simpa only [p, Nat.mul_one, pow_one] using (hm 1 (by omega)).1
  have hxa : ExecWithin w startBlock x a 4 := start_exec i x hi hb hs h₂ hh' hm'
  have hay : ExecWithin w readHeight a y 5 := height_exec a
    (by simp +decide [a]) (by simpa +decide [a] using hh) (by simpa +decide [a] using h₁)
    (by simpa +decide [a] using h₂) (by simpa +decide [a] using h₀) hf (hm k hlim).2
  refine ⟨y, hxa.seq hay, rfl, by simp +decide [y, a], by simp +decide [y, value],
    Data.set_regs_self .., ?_⟩
  intro r hA hB hC hD hE
  simp only [y, a, Data.set_regs_of_ne hA, Data.set_regs_of_ne hB, Data.set_regs_of_ne hC,
    Data.set_regs_of_ne hD, Data.set_regs_of_ne hE]

private theorem start_execFor {w m base factor : ℕ} (i : Fin 61) (x : Data 54)
    (hi : x.regs stage = i.val) (hb : x.regs weights = base) (hs : x.regs stride = 2 * (m + 1))
    (h₂ : x.regs two = 2) (hf : Fits w (CacheSetup.weightBase m base i + 2))
    (hm : x.mem (CacheSetup.weightBase m base i + 2) = factor) :
    let p := CacheSetup.weightBase m base i
    ExecWithin w startBlock x (((x.set start p).set address (p + 2)).set unsetWord (factor)) 4 := by
  intro p
  have hk := hf.of_le (show i.val * (2 * (m + 1)) ≤ p + 2 from
    (Nat.le_add_left ..).trans (Nat.le_add_right ..))
  have hp := hf.of_le (show p ≤ p + 2 by omega)
  unfold startBlock
  change Fits w (base + i.val * (2 * (m + 1)) + 2) at hf
  change Fits w (base + i.val * (2 * (m + 1))) at hp
  change x.mem (base + i.val * (2 * (m + 1)) + 2) = factor at hm
  ram_eval [hi, hb, hs, h₂, hf, hk, hp, hm, p, CacheSetup.weightBase, Data.set_set]

/-- Two reads provide the exact inputs required by the constant-time header
writer. The rank loop starts at the beginning of its fixed table. -/
theorem read_execFor {w m b k : ℕ} (i : Fin 61) (x : Data 54)
    (cap factor : ℕ) (valueAt : ℕ → ℕ)
    (hi : x.regs stage = i.val) (hb : x.regs weights = b) (hs : x.regs stride = 2 * (m + 1))
    (hh : x.regs height = k) (h₀ : x.regs zero = 0) (h₁ : x.regs one = 1) (h₂ : x.regs two = 2)
    (hf : Fits w (CacheSetup.weightBase m b i + 2 * k + 1))
    (hpos : 0 < k) (hlim : k ≤ cap)
    (hm : ∀ j ≤ cap, x.mem (CacheSetup.weightBase m b i + 2 * j) = factor ^ j ∧
      x.mem (CacheSetup.weightBase m b i + 2 * j + 1) = valueAt j) :
    ∃ y, ExecWithin w read x y 9 ∧ y.mem = x.mem ∧
      y.regs unsetWord = factor ∧ y.regs score = valueAt k ∧
      y.regs rankCursor = 0 ∧
      ∀ r, r ≠ start → r ≠ address → r ≠ unsetWord → r ≠ score → r ≠ rankCursor → y.regs r = x.regs r := by
  let p := CacheSetup.weightBase m b i
  let value := valueAt k
  let a := ((x.set start p).set address (p + 2)).set unsetWord (factor)
  let y := ((a.set address (p + 2 * k + 1)).set score value).set rankCursor 0
  have hh' : Fits w (p + 2) := hf.of_le (by omega)
  have hm' : x.mem (p + 2) = factor := by
    simpa only [p, Nat.mul_one, pow_one] using (hm 1 (by omega)).1
  have hxa : ExecWithin w startBlock x a 4 := start_execFor i x hi hb hs h₂ hh' hm'
  have hay : ExecWithin w readHeight a y 5 := height_exec a
    (by simp +decide [a]) (by simpa +decide [a] using hh) (by simpa +decide [a] using h₁)
    (by simpa +decide [a] using h₂) (by simpa +decide [a] using h₀) hf (hm k hlim).2
  refine ⟨y, hxa.seq hay, rfl, by simp +decide [y, a], by simp +decide [y, value],
    Data.set_regs_self .., ?_⟩
  intro r hA hB hC hD hE
  simp only [y, a, Data.set_regs_of_ne hA, Data.set_regs_of_ne hB, Data.set_regs_of_ne hC,
    Data.set_regs_of_ne hD, Data.set_regs_of_ne hE]

end Rubik.Cube.Slotnet61.SelectorIncidence
