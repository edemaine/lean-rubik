module

public import Rubik.Slotnet61CacheStage
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Initialize the three cache stages and retain their score tables for the
selector descriptor writer. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.CacheSetup

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters

def stageID (i : Fin 3) : Fin 61 := ![0, 1, 31] i

theorem stageID_inj : Function.Injective stageID := by decide

theorem stageID_range (i : Fin 61) : i ∈ sparseStages ↔ ∃ k, stageID k = i := by fin_cases i <;> decide

def bank (i : Fin 3) (r : Fin 39) : Fin 117 := ⟨i.val * 39 + r.val, by omega⟩

private theorem bank_inj (i : Fin 3) : Function.Injective (bank i) := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem bank_sep {i j : Fin 3} (h : i ≠ j) (a b : Fin 39) : bank i a ≠ bank j b := by
  intro h'
  have he := congrArg Fin.val h'
  change i.val * 39 + a.val = j.val * 39 + b.val at he
  exact h (Fin.ext (by have := a.isLt; have := b.isLt; omega))

def code : Code .standard 117 :=
  .seq (CacheStage.code.rename (bank 0))
    (.seq (CacheStage.code.rename (bank 1)) (CacheStage.code.rename (bank 2)))

def weightBase (m base : ℕ) (i : Fin 61) : ℕ := base + i.val * (2 * (m + 1))

def stageBase (m origin : ℕ) (i : Fin 61) : ℕ := cacheStart origin m + i.val * DenseCacheSetup.length m

structure Ready (x : Data 39) (m d W u table out : ℕ) (i : Fin 61) : Prop where
  seed : WeightSeedRAM.Registers (x.comap CacheStage.seedBank) (11440 * u) (substripLimit i u)
  seedStart : (x.comap CacheStage.seedBank).regs WeightSeedRAM.cursor = 0
  seedOne : (x.comap CacheStage.seedBank).regs WeightSeedRAM.scale = 1
  tableRegs : ColumnWeightTableRAM.Registers (x.comap CacheStage.tableBank) (tableHeight m u i + 1) table (unset i) den
  tableStart : (x.comap CacheStage.tableBank).regs ColumnWeightTableRAM.cursor = 0
  tableOne : (x.comap CacheStage.tableBank).regs ColumnWeightTableRAM.product = 1
  cache : DenseCacheSetup.Registers (x.comap CacheStage.cacheBank) m d W (substripWidth i u) table
  cacheStart : (x.comap CacheStage.cacheBank).regs DenseCacheSetup.index = 0
  cacheOut : (x.comap CacheStage.cacheBank).regs DenseCacheSetup.dest = out

private theorem Ready.frame {x y : Data 39} {m d W u b out : ℕ} {i : Fin 61}
    (h : Ready x m d W u b out i) (hr : y.regs = x.regs) : Ready y m d W u b out i := by
  cases x with
  | mk xreg xmem =>
    cases y with
    | mk yreg ymem =>
      change yreg = xreg at hr
      subst yreg
      obtain ⟨⟨a, b, c, e, f⟩, g, j, ⟨k, l, p, q, r, s⟩, t, v, ⟨aa, ab, ac, ad, ae, af, ag, ah⟩, ai, aj⟩ := h
      exact ⟨⟨a, b, c, e, f⟩, g, j, ⟨k, l, p, q, r, s⟩, t, v, ⟨aa, ab, ac, ad, ae, af, ag, ah⟩, ai, aj⟩

structure Memory (m d W u table out : ℕ) (i : Fin 61) (mem : ℕ → ℕ) : Prop where
  cache : ∀ j < DenseCacheSetup.length m, mem (out + j) =
    unset i ^ DenseCacheSetup.heightAt m d W (substripWidth i u) j
  table : ∀ j ≤ tableHeight m u i, mem (table + 2 * j) = unset i ^ j ∧
    mem (table + 2 * j + 1) = weight (11440 * u) j (substripLimit i u)

private theorem height_le (m u : ℕ) (i : Fin 61) : tableHeight m u i ≤ m := min_le_left ..

def time (m u : ℕ) (i : Fin 61) : ℕ :=
  26 * DenseCacheSetup.length m + 68640 * u + 11 * (tableHeight m u i + 1) + 7

private theorem exec_stage {w m d W u table origin : ℕ} (hd : d ≤ m) (i : Fin 3)
    (x : Data 117)
    (hr : Ready (x.comap (bank i)) m d W u (weightBase m table (stageID i))
      (stageBase m origin (stageID i)) (stageID i))
    (hwidth : scoreWordWidth m u ≤ w) (hfit : Fits w (cacheStart origin m + 61 * DenseCacheSetup.length m))
    (hcoords : Fits w (m + W)) (hgap : table + 122 * (m + 1) + 2 ≤ cacheStart origin m) :
    let s := stageID i
    let b := weightBase m table s
    let out := stageBase m origin s
    ∃ y, ExecWithin w (CacheStage.code.rename (bank i)) x y (time m u s) ∧
      Memory m d W u b out s y.mem ∧
      (∀ a, (a < out ∨ out + DenseCacheSetup.length m ≤ a) →
        (a < b ∨ b + 2 * (m + 1) ≤ a) → y.mem a = x.mem a) ∧
      ∀ j, j ≠ i → (y.comap (bank j)).regs = (x.comap (bank j)).regs := by
  intro s b out
  have hs : s.val + 1 ≤ 61 := s.isLt
  have hle : out + DenseCacheSetup.length m ≤ cacheStart origin m + 61 * DenseCacheSetup.length m := by
    unfold out stageBase
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _
  have hb : b + 2 * (tableHeight m u s + 1) + 2 ≤ out := by
    have htable := Nat.mul_le_mul_right (2 * (m + 1)) hs
    rw [Nat.succ_mul] at htable
    have hh := height_le m u s
    have hp : 61 * (2 * (m + 1)) = 122 * (m + 1) := by ring
    have ho : cacheStart origin m ≤ out := Nat.le_add_right ..
    change table + s.val * (2 * (m + 1)) + 2 * (tableHeight m u s + 1) + 2 ≤ out
    omega
  obtain ⟨y, hy, ⟨hmem, htable, hframe⟩, hregs⟩ := ExecWithin.rename_post (bank_inj i)
    (CacheStage.exec s hd (x.comap (bank i)) hr.seed hr.seedStart hr.seedOne hr.tableRegs hr.tableStart
      hr.tableOne hr.cache hr.cacheStart hr.cacheOut hwidth (hfit.of_le hle) hcoords hb)
  refine ⟨y, hy, ⟨hmem, htable⟩, ?_, ?_⟩
  · intro a ha hb'
    exact hframe a ha (hb'.imp_right (fun h => by
      change b + 2 * (tableHeight m u s + 1) ≤ a
      have := height_le m u s
      omega))
  · intro j hj
    funext r
    exact hregs (bank j r) (fun k => bank_sep hj.symm k r)

private theorem outside {base step i j k : ℕ} (hne : i ≠ j) (hk : k < step) :
    base + i * step + k < base + j * step ∨
      base + j * step + step ≤ base + i * step + k := by
  rcases lt_or_gt_of_ne hne with h | h
  · left
    have hmul := Nat.mul_le_mul_right step h
    rw [Nat.succ_mul] at hmul
    omega
  · right
    have hmul := Nat.mul_le_mul_right step h
    rw [Nat.succ_mul] at hmul
    omega

private theorem memory_frame {m d W u base origin : ℕ} {a b : Fin 61} {x y : ℕ → ℕ}
    (hne : a ≠ b) (hg : base + 122 * (m + 1) + 2 ≤ cacheStart origin m)
    (hx : Memory m d W u (weightBase m base a) (stageBase m origin a) a x)
    (hf : ∀ j, (j < stageBase m origin b ∨ stageBase m origin b + DenseCacheSetup.length m ≤ j) →
      (j < weightBase m base b ∨ weightBase m base b + 2 * (m + 1) ≤ j) → y j = x j) :
    Memory m d W u (weightBase m base a) (stageBase m origin a) a y := by
  have hn : a.val ≠ b.val := fun h => hne (Fin.ext h)
  have ht (s : Fin 61) : weightBase m base s + 2 * (m + 1) ≤ cacheStart origin m := by
    have h := Nat.mul_le_mul_right (2 * (m + 1)) s.isLt
    rw [Nat.succ_mul, show 61 * (2 * (m + 1)) = 122 * (m + 1) by ring] at h
    unfold weightBase
    omega
  constructor
  · intro k hk
    have ha : cacheStart origin m ≤ stageBase m origin a + k := by unfold stageBase; omega
    exact (hf (stageBase m origin a + k) (outside hn hk) (.inr ((ht b).trans ha))).trans (hx.cache k hk)
  · intro k hk
    have ho : 2 * k + 1 < 2 * (m + 1) := by have := height_le m u a; omega
    have hg' : weightBase m base a + (2 * k + 1) < stageBase m origin b := by
      have ha := ht a
      have hb : cacheStart origin m ≤ stageBase m origin b := Nat.le_add_right ..
      omega
    obtain ⟨h₁, h₂⟩ := hx.table k hk
    have he₁ := hf (weightBase m base a + 2 * k) (.inl (by omega))
      (outside hn (show 2 * k < 2 * (m + 1) by omega))
    have he₂ := hf (weightBase m base a + (2 * k + 1)) (.inl hg') (outside hn ho)
    rw [← Nat.add_assoc] at he₂
    exact ⟨he₁.trans h₁, he₂.trans h₂⟩

/-- The complete cache setup computes the relevant entries and the three
score tables in quadratic time. -/
theorem exec {w m d W u table origin : ℕ} (hd : d ≤ m) (x : Data 117)
    (hr : ∀ i, Ready (x.comap (bank i)) m d W u (weightBase m table (stageID i))
      (stageBase m origin (stageID i)) (stageID i))
    (hwidth : scoreWordWidth m u ≤ w) (hfit : Fits w (cacheStart origin m + 61 * DenseCacheSetup.length m))
    (hcoords : Fits w (m + W)) (hgap : table + 122 * (m + 1) + 2 ≤ cacheStart origin m)
    (hu : u ≤ m + 1) :
    ∃ y, ExecWithin w code x y ((78 * letters + 205974) * (m + 1) ^ 2) ∧
      (∀ s ∈ sparseStages, Memory m d W u (weightBase m table s) (stageBase m origin s) s y.mem) ∧
      ∀ a, (a < table ∨ table + 122 * (m + 1) ≤ a) →
        (a < cacheStart origin m ∨ cacheStart origin m + 61 * DenseCacheSetup.length m ≤ a) →
        y.mem a = x.mem a := by
  obtain ⟨y0, hy0, hm0, hf0, hr0⟩ := exec_stage hd 0 x (hr 0) hwidth hfit hcoords hgap
  obtain ⟨y1, hy1, hm1, hf1, hr1⟩ := exec_stage hd 1 y0
    ((hr 1).frame (hr0 1 (by decide))) hwidth hfit hcoords hgap
  obtain ⟨y2, hy2, hm2, hf2, _⟩ := exec_stage hd 2 y1
    ((hr 2).frame ((hr1 2 (by decide)).trans (hr0 2 (by decide)))) hwidth hfit hcoords hgap
  have hcost (s : Fin 61) :
      time m u s ≤ (26 * letters + 68658) * (m + 1) ^ 2 := by
    have hsq : m + 1 ≤ (m + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hlen : DenseCacheSetup.length m ≤ letters * (m + 1) ^ 2 := by
      have h : m ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) _
      unfold DenseCacheSetup.length
      simpa only [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_left letters h
    have hheight := height_le m u s
    unfold time
    calc
      _ ≤ 26 * (letters * (m + 1) ^ 2) + 68640 * (m + 1) + 11 * (m + 1) + 7 := by omega
      _ ≤ 26 * (letters * (m + 1) ^ 2) + 68658 * (m + 1) ^ 2 := by omega
      _ = _ := by ring
  refine ⟨y2, (hy0.seq (hy1.seq hy2)).mono ?_, ?_, ?_⟩
  · calc
      _ ≤ 3 * ((26 * letters + 68658) * (m + 1) ^ 2) := by
        have h₀ := hcost (stageID 0)
        have h₁ := hcost (stageID 1)
        have h₂ := hcost (stageID 2)
        omega
      _ = _ := by ring
  · intro s hs
    obtain ⟨k, rfl⟩ := (stageID_range s).mp hs
    fin_cases k
    · exact memory_frame (by decide) hgap (memory_frame (by decide) hgap hm0 hf1) hf2
    · exact memory_frame (by decide) hgap hm1 hf2
    · exact hm2
  · intro a ha hb
    have h₀ (s : Fin 61) : a < weightBase m table s ∨ weightBase m table s + 2 * (m + 1) ≤ a := by
      have h := Nat.mul_le_mul_right (2 * (m + 1)) s.isLt
      rw [Nat.succ_mul, show 61 * (2 * (m + 1)) = 122 * (m + 1) by ring] at h
      unfold weightBase
      omega
    have h₁ (s : Fin 61) : a < stageBase m origin s ∨ stageBase m origin s + DenseCacheSetup.length m ≤ a := by
      have h := Nat.mul_le_mul_right (DenseCacheSetup.length m) s.isLt
      rw [Nat.succ_mul] at h
      unfold stageBase
      omega
    exact (hf2 a (h₁ _) (h₀ _)).trans ((hf1 a (h₁ _) (h₀ _)).trans (hf0 a (h₁ _) (h₀ _)))

end Rubik.Cube.Slotnet61.CacheSetup
