module

public import Rubik.ColumnScoreMinRAM
public import Rubik.ColumnCacheRAM
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Find the best trial for one depth, then apply just that trial to the cache. -/

@[expose] public section

namespace Rubik.ColumnSelectionRAM

open Cslib.WordRAM

def selectBank (r : Fin 16) : Fin 17 := Fin.castLE (by decide) r
def cacheBank : Fin 11 → Fin 17 := selectBank ∘ ColumnScoreMinRAM.bank

abbrev source : Fin 17 := selectBank ColumnScoreMinRAM.source
abbrev stride : Fin 17 := selectBank ColumnScoreMinRAM.stride
abbrev cursor : Fin 17 := cacheBank ColumnScoresRAM.cursor
abbrev best : Fin 17 := selectBank ColumnScoreMinRAM.best
abbrev base : Fin 17 := 16

def save : Code .standard 17 := ram[base ← source]

def prepareCommit : Code .standard 17 := ram[
  source ← stride * best;
  source ← base + source;
  cursor ← #0 ]

def code : Code .standard 17 := .seq save (.seq (ColumnScoreMinRAM.code.rename selectBank)
  (.seq prepareCommit (ColumnCacheRAM.code.rename cacheBank)))

theorem exec {W src n q ceiling : ℕ} (x : Data 17)
    (hr : ColumnScoreMinRAM.Registers (x.comap selectBank) n q)
    (hq : 0 < q) (hi : (x.comap selectBank).regs ColumnScoreMinRAM.index = 0)
    (hs : x.regs source = src) (hc : (x.comap selectBank).regs ColumnScoreMinRAM.cost = ceiling)
    (hspace : Fits W (src + 4 * n * q + 4)) (hqFit : Fits W q)
    (hfit : ∀ i < q, ColumnScoreMinRAM.FitsTrial W x.mem (src + 4 * n * i) n)
    (hceiling : ∀ i < q, ColumnScoreMinRAM.first x.mem src n i < ceiling)
    (hdistinct : ∀ i < q, ∀ a < n, ∀ b < n,
      x.mem (src + 4 * n * i + 4 * a) = x.mem (src + 4 * n * i + 4 * b) → a = b)
    (hdisjoint : ∀ i < q, ∀ a < n, x.mem (src + 4 * n * i + 4 * a) < src + 4 * n * i ∨
      src + 4 * n * i + 4 * n ≤ x.mem (src + 4 * n * i + 4 * a)) :
    ∃ y, ExecWithin W code x y ((17 * n + 11) * q + 14 * n + 8) ∧
      let j := y.regs best
      let begin := src + 4 * n * j
      j < q ∧ (∀ i < q, ColumnScoreMinRAM.first x.mem src n j ≤ ColumnScoreMinRAM.first x.mem src n i ∧
        (ColumnScoreMinRAM.first x.mem src n j = ColumnScoreMinRAM.first x.mem src n i → j ≤ i)) ∧
      (∀ a < n, y.mem (x.mem (begin + 4 * a)) = ColumnScoresRAM.replacement x.mem (begin + 4 * a)) ∧
      ∀ a, (∀ b < n, a ≠ x.mem (begin + 4 * b)) → y.mem a = x.mem a := by
  have hb : Function.Injective selectBank := Fin.castLE_injective (by decide)
  have hbc : Function.Injective cacheBank := hb.comp (Fin.castLE_injective (by decide))
  let s := x.set base src
  have he₀ : ExecWithin W save x s 1 := by
    unfold save
    ram_eval [s, hs]
  have hcomap : s.comap selectBank = x.comap selectBank := by
    apply Data.ext
    · funext r
      have h : selectBank r ≠ base := by
        intro he
        have hv := congrArg Fin.val he
        change r.val = 16 at hv
        omega
      simp [s, Data.comap, h]
    · rfl
  obtain ⟨t, he₁, ⟨htMem, ht, htBest, htCost, htMin⟩, htFrame⟩ := ExecWithin.rename_post hb
    (by rw [hcomap]
        exact ColumnScoreMinRAM.exec (x.comap selectBank) hr hq hi hs hc hspace hqFit
          hfit hceiling :
      ∃ z, ExecWithin W ColumnScoreMinRAM.code (s.comap selectBank) z ((17 * n + 11) * q + 2) ∧
        z.mem = x.mem ∧ ColumnScoreMinRAM.Registers z n q ∧ z.regs ColumnScoreMinRAM.best < q ∧
        z.regs ColumnScoreMinRAM.cost = ColumnScoreMinRAM.first x.mem src n (z.regs ColumnScoreMinRAM.best) ∧
        ∀ i < q, z.regs ColumnScoreMinRAM.cost ≤ ColumnScoreMinRAM.first x.mem src n i ∧
          (z.regs ColumnScoreMinRAM.cost = ColumnScoreMinRAM.first x.mem src n i →
            z.regs ColumnScoreMinRAM.best ≤ i))
  let j := t.regs best
  let begin := src + 4 * n * j
  change t.mem = x.mem at htMem
  change j < q at htBest
  have htBase : t.regs base = src := by
    rw [htFrame base (fun k he => by
      have hv := congrArg Fin.val he
      change k.val = 16 at hv
      omega)]
    simp [s]
  have haddr : Fits W (begin + 4 * n + 4) := hspace.of_le (by
    dsimp [begin]
    rw [Nat.add_assoc src, ← Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt htBest)) _) _)
  have hmul : Fits W (4 * n * j) := haddr.of_le (by dsimp [begin]; omega)
  have hstart : Fits W begin := haddr.of_le (by omega)
  let u := (t.set source (4 * n * j)).set source begin |>.set cursor 0
  have he₂ : ExecWithin W prepareCommit t u 3 := by
    have hstride : t.regs stride = 4 * n := ht.trialWidth
    unfold prepareCommit
    ram_eval [u, hstride, htBase, j, begin, hmul, hstart, fits_zero W]
  have huMem : (u.comap cacheBank).mem = x.mem := htMem
  obtain ⟨hdiv, hptr, hread, hnew, _⟩ := hfit j htBest
  obtain ⟨y, he₃, ⟨hyWrite, hyFrame⟩, hyRegs⟩ := ExecWithin.rename_post hbc
    (ColumnCacheRAM.exec (u.comap cacheBank)
      (by change u.regs cursor = 0; simp [u])
      (by simpa +decide [u, Data.comap, cacheBank, selectBank, ColumnScoreMinRAM.bank] using ht.terms)
      (by simp +decide [u, Data.comap, cacheBank, selectBank, ColumnScoreMinRAM.bank])
      (by simpa +decide [u, Data.comap, cacheBank, selectBank, ColumnScoreMinRAM.bank] using ht.increment)
      (by simpa +decide [u, Data.comap, cacheBank, selectBank, ColumnScoreMinRAM.bank] using ht.recordWidth)
      haddr (by rwa [huMem]) (by rwa [huMem]) (by rwa [huMem]) (by rwa [huMem])
      (by rw [huMem]; exact hdistinct j htBest)
      (by rw [huMem]; exact hdisjoint j htBest))
  have hyBest : y.regs best = j := by
    rw [hyRegs best (fun k he => by
      have hv := congrArg Fin.val he
      change k.val = 13 at hv
      omega)]
    simp +decide [u, j, selectBank, ColumnScoreMinRAM.bank]
  refine ⟨y, (he₀.seq (he₁.seq (he₂.seq he₃))).mono (by omega), ?_⟩
  simp only [hyBest]
  refine ⟨htBest, ?_, ?_, ?_⟩
  · intro i hi
    have h := htMin i hi
    rw [htCost] at h
    exact h
  · simpa only [huMem, Data.comap_mem] using hyWrite
  · simpa only [huMem, Data.comap_mem] using hyFrame

end Rubik.ColumnSelectionRAM
