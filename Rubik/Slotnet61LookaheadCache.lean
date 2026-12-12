module

public import Rubik.Slotnet61LookaheadWeightsRAM
public import Rubik.Slotnet61CacheSetup
import all Rubik.Slotnet61CacheStage
import Mathlib.Tactic

/-! Generate both the height table and the initial live products of a
refined stage with the existing arithmetic cache pass. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Cache

open Cslib.WordRAM Scores CacheStage

theorem execStage {w m d W u table out : ℕ} (i : Fin 61) (hd : d ≤ m) (x : Data 39)
    (seedRegs : IntegerScores.WeightSeedRAM.RegistersFor (x.comap seedBank) (exponent u) (blockLimit i u) Scores.inverse den)
    (seedStart : (x.comap seedBank).regs IntegerScores.WeightSeedRAM.cursor = 0)
    (seedOne : (x.comap seedBank).regs IntegerScores.WeightSeedRAM.scale = 1)
    (tableRegs : ColumnWeightTableRAM.Registers (x.comap tableBank) (height m u i + 1) table (unset i) den)
    (tableStart : (x.comap tableBank).regs ColumnWeightTableRAM.cursor = 0)
    (tableOne : (x.comap tableBank).regs ColumnWeightTableRAM.product = 1)
    (cacheRegs : DenseCacheSetup.Registers (x.comap cacheBank) m d W (blockWidth i u) table)
    (cacheStart : (x.comap cacheBank).regs DenseCacheSetup.index = 0)
    (cacheOut : (x.comap cacheBank).regs DenseCacheSetup.dest = out)
    (hwidth : wordWidth m u ≤ w) (hfit : Fits w (out + DenseCacheSetup.length m))
    (hcoords : Fits w (m + W)) (hoff : table + 2 * (height m u i + 1) + 2 ≤ out) :
    let b := blockWidth i u
    let h := height m u i
    ∃ y, ExecWithin w code x y (26 * DenseCacheSetup.length m + 6 * exponent u + 11 * (h + 1) + 7) ∧
      (∀ j < DenseCacheSetup.length m, y.mem (out + j) = unset i ^ DenseCacheSetup.heightAt m d W b j) ∧
      (∀ j ≤ h, y.mem (table + 2 * j) = unset i ^ j ∧
        y.mem (table + 2 * j + 1) = weight u j (blockLimit i u)) ∧
      ∀ a, (a < out ∨ out + DenseCacheSetup.length m ≤ a) →
        (a < table ∨ table + 2 * (h + 1) ≤ a) → y.mem a = x.mem a := by
  intro b h
  obtain ⟨s, hs, ⟨hsm, hseed⟩, hsframe⟩ := ExecWithin.rename_post (Fin.castAdd_injective 7 32)
    (seed_exec (m := m) i (x.comap seedBank) seedRegs seedStart seedOne hwidth)
  let z := s.set CacheStage.scale (Scores.seed u i)
  have ht : ExecWithin w transfer s z 1 := by
    change s.regs CacheStage.seed = Scores.seed u i at hseed
    simpa only [transfer, hseed, z] using (ExecWithin.copy (B := .standard) (w := w) (x := s) (d := CacheStage.scale) (s := CacheStage.seed))
  have htab (j : Fin 12) (hj : j ≠ ColumnWeightTableRAM.scale) :
      (z.comap tableBank).regs j = (x.comap tableBank).regs j := by
    change z.regs (tableBank j) = x.regs (tableBank j)
    rw [show z.regs (tableBank j) = s.regs (tableBank j) from Data.set_regs_of_ne (fun he => hj (table_inj he)) _]
    exact hsframe _ (fun k => seed_before_table k j)
  have hzTab : ColumnWeightTableRAM.Registers (z.comap tableBank) (h + 1) table (unset i) den :=
    ⟨(htab _ (by decide)).trans tableRegs.count, (htab _ (by decide)).trans tableRegs.base,
      (htab _ (by decide)).trans tableRegs.grow, (htab _ (by decide)).trans tableRegs.shrink,
      (htab _ (by decide)).trans tableRegs.constOne, (htab _ (by decide)).trans tableRegs.constTwo⟩
  have hscale : (z.comap tableBank).regs ColumnWeightTableRAM.scale = Scores.seed u i := by
    change z.regs CacheStage.scale = Scores.seed u i
    exact Data.set_regs_self s CacheStage.scale (Scores.seed u i)
  obtain ⟨t, ht', ⟨hvals, htf⟩, htframe⟩ := ExecWithin.rename_post table_inj
    (table_exec (m := m) i (z.comap tableBank) hzTab ((htab _ (by decide)).trans tableStart)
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
  · omega
  · intro j hj
    have hlo : table + 2 * j < out := by omega
    have hlo' : table + 2 * j + 1 < out := by omega
    exact ⟨(hyf _ (.inl hlo)).trans (hvals j hj).1, (hyf _ (.inl hlo')).trans (hvals j hj).2⟩
  · intro a ha hb
    exact (hyf a ha).trans ((htf a hb).trans (congrFun hsm a))

open CacheSetup IntegerScores.DepthPass
open IntegerScores (letters)

def bank (i : Fin 61) (r : Fin 39) : Fin 2379 := ⟨i.val * 39 + r.val, by omega⟩

private theorem bank_inj (i : Fin 61) : Function.Injective (bank i) := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem bank_sep {i j : Fin 61} (h : i ≠ j) (a b : Fin 39) : bank i a ≠ bank j b := by
  intro h'
  have he := congrArg Fin.val h'
  change i.val * 39 + a.val = j.val * 39 + b.val at he
  exact h (Fin.ext (by have := a.isLt; have := b.isLt; omega))

def stagesCode : List (Fin 61) → Code .standard 2379
  | [] => .op (.copy 0 0)
  | i :: is => .seq (CacheStage.code.rename (bank i)) (stagesCode is)

def code : Code .standard 2379 := stagesCode (List.finRange 61)

structure Ready (x : Data 39) (m d W u table out : ℕ) (i : Fin 61) : Prop where
  seed : IntegerScores.WeightSeedRAM.RegistersFor (x.comap CacheStage.seedBank) (exponent u) (blockLimit i u) Scores.inverse den
  seedStart : (x.comap CacheStage.seedBank).regs IntegerScores.WeightSeedRAM.cursor = 0
  seedOne : (x.comap CacheStage.seedBank).regs IntegerScores.WeightSeedRAM.scale = 1
  tableRegs : ColumnWeightTableRAM.Registers (x.comap CacheStage.tableBank) (height m u i + 1) table (unset i) den
  tableStart : (x.comap CacheStage.tableBank).regs ColumnWeightTableRAM.cursor = 0
  tableOne : (x.comap CacheStage.tableBank).regs ColumnWeightTableRAM.product = 1
  cache : DenseCacheSetup.Registers (x.comap CacheStage.cacheBank) m d W (blockWidth i u) table
  cacheStart : (x.comap CacheStage.cacheBank).regs DenseCacheSetup.index = 0
  cacheOut : (x.comap CacheStage.cacheBank).regs DenseCacheSetup.dest = out

theorem Ready.frame {x y : Data 39} {m d W u b out : ℕ} {i : Fin 61}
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
    unset i ^ DenseCacheSetup.heightAt m d W (blockWidth i u) j
  table : ∀ j ≤ height m u i, mem (table + 2 * j) = unset i ^ j ∧
    mem (table + 2 * j + 1) = weight u j (blockLimit i u)

private theorem height_le (m u : ℕ) (i : Fin 61) : height m u i ≤ m := min_le_left ..

def time (m u : ℕ) (i : Fin 61) : ℕ :=
  26 * DenseCacheSetup.length m + 6 * exponent u + 11 * (height m u i + 1) + 7

private theorem exec_stage {w m d W u table origin : ℕ} (hd : d ≤ m) (i : Fin 61)
    (x : Data 2379)
    (hr : Ready (x.comap (bank i)) m d W u (weightBase m table i)
      (stageBase m origin i) i)
    (hwidth : wordWidth m u ≤ w) (hfit : Fits w (cacheStart origin m + 61 * DenseCacheSetup.length m))
    (hcoords : Fits w (m + W)) (hgap : table + 122 * (m + 1) + 2 ≤ cacheStart origin m) :
    let s := i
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
  have hb : b + 2 * (height m u s + 1) + 2 ≤ out := by
    have htable := Nat.mul_le_mul_right (2 * (m + 1)) hs
    rw [Nat.succ_mul] at htable
    have hh := height_le m u s
    have hp : 61 * (2 * (m + 1)) = 122 * (m + 1) := by ring
    have ho : cacheStart origin m ≤ out := Nat.le_add_right ..
    change table + s.val * (2 * (m + 1)) + 2 * (height m u s + 1) + 2 ≤ out
    omega
  obtain ⟨y, hy, ⟨hmem, htable, hframe⟩, hregs⟩ := ExecWithin.rename_post (bank_inj i)
    (execStage s hd (x.comap (bank i)) hr.seed hr.seedStart hr.seedOne hr.tableRegs hr.tableStart
      hr.tableOne hr.cache hr.cacheStart hr.cacheOut hwidth (hfit.of_le hle) hcoords hb)
  refine ⟨y, hy, ⟨hmem, htable⟩, ?_, ?_⟩
  · intro a ha hb'
    exact hframe a ha (hb'.imp_right (fun h => by
      change b + 2 * (height m u s + 1) ≤ a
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

private theorem exec_stages {w m d W u table origin : ℕ} (hd : d ≤ m) (x : Data 2379)
    (is : List (Fin 61)) (hn : is.Nodup)
    (hr : ∀ i ∈ is, Ready (x.comap (bank i)) m d W u (weightBase m table i)
      (stageBase m origin i) i)
    (hwidth : wordWidth m u ≤ w) (hfit : Fits w (cacheStart origin m + 61 * DenseCacheSetup.length m))
    (hcoords : Fits w (m + W)) (hgap : table + 122 * (m + 1) + 2 ≤ cacheStart origin m)
    (hu : defaultBits * u ≤ m + 1)
    (hdone : ∀ i ∉ is, Memory m d W u (weightBase m table i)
      (stageBase m origin i) i x.mem) :
    ∃ y, ExecWithin w (stagesCode is) x y ((26 * letters + 90018) * (m + 1)^2 * is.length + 1) ∧
      (∀ i, Memory m d W u (weightBase m table i) (stageBase m origin i) i y.mem) ∧
      ∀ a, (a < table ∨ table + 122 * (m + 1) ≤ a) →
        (a < cacheStart origin m ∨ cacheStart origin m + 61 * DenseCacheSetup.length m ≤ a) →
        y.mem a = x.mem a := by
  have hcost (s : Fin 61) :
      time m u s ≤ (26 * letters + 90018) * (m + 1) ^ 2 := by
    have hsq : m + 1 ≤ (m + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hlen : DenseCacheSetup.length m ≤ letters * (m + 1) ^ 2 := by
      have h : m ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) _
      unfold DenseCacheSetup.length
      simpa only [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_left letters h
    have hheight := height_le m u s
    have he : exponent u ≤ 15000 * (m + 1) := exponent_bound hu
    unfold time
    calc
      _ ≤ 26 * (letters * (m + 1) ^ 2) + 90000 * (m + 1) + 11 * (m + 1) + 7 := by omega
      _ ≤ 26 * (letters * (m + 1) ^ 2) + 90018 * (m + 1) ^ 2 := by omega
      _ = _ := by ring
  induction is generalizing x with
  | nil =>
    have he : x.set 0 (x.regs 0) = x := by cases x; simp [Data.set]
    have h : ExecWithin w (stagesCode []) x x 1 := by
      simpa only [stagesCode, he] using (ExecWithin.copy (w := w) (B := .standard) (x := x) (d := 0) (s := 0))
    exact ⟨x, by simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add] using h,
      fun i => hdone i (by simp), fun _ _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨hni, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨z, hz, hm, hf, hzregs⟩ := exec_stage hd i x (hr i List.mem_cons_self) hwidth hfit hcoords hgap
    have hNext (j : Fin 61) (hj : j ∈ is) : Ready (z.comap (bank j)) m d W u
        (weightBase m table j) (stageBase m origin j) j :=
      (hr j (List.mem_cons_of_mem i hj)).frame (hzregs j (by intro he; subst j; exact hni hj))
    have hDone (j : Fin 61) (hj : j ∉ is) : Memory m d W u
        (weightBase m table j) (stageBase m origin j) j z.mem := by
      by_cases he : j = i
      · subst j
        exact hm
      · exact memory_frame (he) hgap
          (hdone j (fun hp => (List.mem_cons.mp hp).elim he hj)) hf
    obtain ⟨y, hy, hAll, hyFrame⟩ := ih z hn' hNext hDone
    refine ⟨y, (hz.seq hy).mono ?_, hAll, ?_⟩
    · rw [List.length_cons, Nat.mul_succ]
      have := hcost i
      omega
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
      exact (hyFrame a ha hb).trans (hf a (h₁ _) (h₀ _))

/-- Compute the relevant caches and weight tables in quadratic time. -/
theorem exec {w m d W u table origin : ℕ} (hd : d ≤ m) (x : Data 2379)
    (hr : ∀ i, Ready (x.comap (bank i)) m d W u (weightBase m table i)
      (stageBase m origin i) i)
    (hwidth : wordWidth m u ≤ w) (hfit : Fits w (cacheStart origin m + 61 * DenseCacheSetup.length m))
    (hcoords : Fits w (m + W)) (hgap : table + 122 * (m + 1) + 2 ≤ cacheStart origin m)
    (hu : defaultBits * u ≤ m + 1) :
    ∃ y, ExecWithin w code x y ((1586 * letters + 5491099) * (m + 1) ^ 2) ∧
      (∀ s, Memory m d W u (weightBase m table s) (stageBase m origin s) s y.mem) ∧
      ∀ a, (a < table ∨ table + 122 * (m + 1) ≤ a) →
        (a < cacheStart origin m ∨ cacheStart origin m + 61 * DenseCacheSetup.length m ≤ a) →
        y.mem a = x.mem a := by
  obtain ⟨y, hy, hm, hf⟩ := exec_stages hd x (List.finRange 61) (List.nodup_finRange 61)
    (fun i _ => hr i) hwidth hfit hcoords hgap hu
    (fun i hi => (hi (List.mem_finRange i)).elim)
  refine ⟨y, hy.mono ?_, ?_, hf⟩
  · rw [List.length_finRange]
    have hs : 1 ≤ (m + 1)^2 := pow_pos (Nat.succ_pos m) _
    calc
      _ = (1586 * letters + 5491098) * (m + 1)^2 + 1 := by ring
      _ ≤ (1586 * letters + 5491098) * (m + 1)^2 + (m + 1)^2 := Nat.add_le_add_left hs _
      _ = _ := by ring
  · exact hm

end Rubik.Cube.Slotnet61.Lookahead.Cache
