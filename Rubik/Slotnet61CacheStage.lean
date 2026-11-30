module

public import Rubik.Slotnet61DenseCacheSetup
public import Rubik.Slotnet61WeightTable
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Produce the stage-height table and use it to fill a cache stage. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.CacheStage

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters

def seedBank (i : Fin 7) : Fin 39 := Fin.castAdd 32 i
def tableBank (i : Fin 12) : Fin 39 := ⟨7 + i.val, by omega⟩
def cacheBank (i : Fin 20) : Fin 39 := Fin.natAdd 19 i

abbrev scale := tableBank ColumnWeightTableRAM.scale
abbrev seed := seedBank WeightSeedRAM.scale

def transfer : Code .standard 39 := ram[scale ← seed]

def code : Code .standard 39 := .seq (WeightSeedRAM.code.rename seedBank)
  (.seq transfer (.seq (ColumnWeightTableRAM.code.rename tableBank) (DenseCacheSetup.code.rename cacheBank)))

private theorem table_inj : Function.Injective tableBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem seed_before_table (i : Fin 7) (j : Fin 12) : seedBank i ≠ tableBank j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 7 + j.val at hv
  have := i.isLt
  omega

private theorem seed_before_cache (i : Fin 7) (j : Fin 20) : seedBank i ≠ cacheBank j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 19 + j.val at hv
  have := i.isLt
  omega

private theorem table_before_cache (i : Fin 12) (j : Fin 20) : tableBank i ≠ cacheBank j := by
  intro h
  have hv := congrArg Fin.val h
  change 7 + i.val = 19 + j.val at hv
  have := i.isLt
  omega

theorem exec {w m d W u table out : ℕ} (i : Fin 61) (hd : d ≤ m) (x : Data 39)
    (seedRegs : WeightSeedRAM.Registers (x.comap seedBank) (11440 * u) (substripLimit i u))
    (seedStart : (x.comap seedBank).regs WeightSeedRAM.cursor = 0)
    (seedOne : (x.comap seedBank).regs WeightSeedRAM.scale = 1)
    (tableRegs : ColumnWeightTableRAM.Registers (x.comap tableBank) (tableHeight m u i + 1) table (unset i) den)
    (tableStart : (x.comap tableBank).regs ColumnWeightTableRAM.cursor = 0)
    (tableOne : (x.comap tableBank).regs ColumnWeightTableRAM.product = 1)
    (cacheRegs : DenseCacheSetup.Registers (x.comap cacheBank) m d W (substripWidth i u) table)
    (cacheStart : (x.comap cacheBank).regs DenseCacheSetup.index = 0)
    (cacheOut : (x.comap cacheBank).regs DenseCacheSetup.dest = out)
    (hwidth : scoreWordWidth m u ≤ w) (hfit : Fits w (out + DenseCacheSetup.length m))
    (hcoords : Fits w (m + W)) (hoff : table + 2 * (tableHeight m u i + 1) + 2 ≤ out) :
    let b := substripWidth i u
    let h := tableHeight m u i
    ∃ y, ExecWithin w code x y (26 * DenseCacheSetup.length m + 68640 * u + 11 * (h + 1) + 7) ∧
      (∀ j < DenseCacheSetup.length m, y.mem (out + j) = unset i ^ DenseCacheSetup.heightAt m d W b j) ∧
      (∀ j ≤ h, y.mem (table + 2 * j) = unset i ^ j ∧
        y.mem (table + 2 * j + 1) = weight (11440 * u) j (substripLimit i u)) ∧
      ∀ a, (a < out ∨ out + DenseCacheSetup.length m ≤ a) →
        (a < table ∨ table + 2 * (h + 1) ≤ a) → y.mem a = x.mem a := by
  intro b h
  obtain ⟨s, hs, ⟨hsm, hseed⟩, hsframe⟩ := ExecWithin.rename_post (Fin.castAdd_injective 7 32)
    (WeightSeedRAM.exec i (x.comap seedBank) seedRegs seedStart seedOne hwidth)
  let z := s.set scale (weightSeed i u)
  have ht : ExecWithin w transfer s z 1 := by
    change s.regs seed = weightSeed i u at hseed
    simpa only [transfer, hseed, z] using (ExecWithin.copy (B := .standard) (w := w) (x := s) (d := scale) (s := seed))
  have htab (j : Fin 12) (hj : j ≠ ColumnWeightTableRAM.scale) :
      (z.comap tableBank).regs j = (x.comap tableBank).regs j := by
    change z.regs (tableBank j) = x.regs (tableBank j)
    rw [show z.regs (tableBank j) = s.regs (tableBank j) from Data.set_regs_of_ne (fun he => hj (table_inj he)) _]
    exact hsframe _ (fun k => seed_before_table k j)
  have hzTab : ColumnWeightTableRAM.Registers (z.comap tableBank) (h + 1) table (unset i) den :=
    ⟨(htab _ (by decide)).trans tableRegs.count, (htab _ (by decide)).trans tableRegs.base,
      (htab _ (by decide)).trans tableRegs.grow, (htab _ (by decide)).trans tableRegs.shrink,
      (htab _ (by decide)).trans tableRegs.constOne, (htab _ (by decide)).trans tableRegs.constTwo⟩
  have hscale : (z.comap tableBank).regs ColumnWeightTableRAM.scale = weightSeed i u := by
    change z.regs scale = weightSeed i u
    exact Data.set_regs_self s scale (weightSeed i u)
  obtain ⟨t, ht', ⟨hvals, htf⟩, htframe⟩ := ExecWithin.rename_post table_inj
    (exec_weight_table (m := m) i (z.comap tableBank) hzTab ((htab _ (by decide)).trans tableStart)
      ((htab _ (by decide)).trans tableOne) hscale hwidth (hfit.of_le (hoff.trans (Nat.le_add_right ..))))
  have hregs : (t.comap cacheBank).regs = (x.comap cacheBank).regs := by
    funext j
    change t.regs (cacheBank j) = x.regs (cacheBank j)
    exact (htframe _ (fun i => table_before_cache i j)).trans
      ((Data.set_regs_of_ne (table_before_cache ColumnWeightTableRAM.scale j).symm _).trans
        (hsframe _ (fun i => seed_before_cache i j)))
  have hreg : DenseCacheSetup.Registers (t.comap cacheBank) m d W b table := by
    cases cacheRegs
    constructor <;> rw [hregs] <;> assumption
  have htable : table + 2 * min m b < out := by change table + 2 * h < out; omega
  obtain ⟨y, hy, ⟨hcache, hyf⟩, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 20 19)
    (DenseCacheSetup.exec (factor := unset i) (t.comap cacheBank) hreg (hd := hd)
      (by rwa [hregs]) (by rwa [hregs]) hcoords hfit htable (fun j hj => (hvals j hj).1))
  refine ⟨y, (hs.seq (ht.seq (ht'.seq hy))).mono ?_, hcache, ?_, ?_⟩
  · have he : 6 * (11440 * u) = 68640 * u := by ring
    rw [he]
    omega
  · intro j hj
    have hlo : table + 2 * j < out := by omega
    have hlo' : table + 2 * j + 1 < out := by omega
    exact ⟨(hyf _ (.inl hlo)).trans (hvals j hj).1, (hyf _ (.inl hlo')).trans (hvals j hj).2⟩
  · intro a ha hb
    exact (hyf a ha).trans ((htf a hb).trans (congrFun hsm a))

end Rubik.Cube.Slotnet61.CacheStage
