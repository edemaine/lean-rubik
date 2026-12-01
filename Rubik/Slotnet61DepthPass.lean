module

public import Rubik.Slotnet61DepthHeaders
public import Rubik.Slotnet61DepthIncidence
public import Rubik.Slotnet61AssignmentPrefix
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Iterate the greedy depth step. A header supplies the buffers of each
depth, and a completed step updates the cache and saves its rank. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores.DepthPass

open Cslib.WordRAM DepthHeaders

def advance : Code .standard 46 := ram[cursor ← cursor + one]
def step : Code .standard 46 :=
  .seq DepthHeaders.code (.seq (DepthSelection.code.rename depthBank) advance)
def code : Code .standard 46 := .loop (.lt cursor limit) step

def budget (m : ℕ) : ℕ :=
  (37 * letters + 14) * (22 * letters * m) + 11 * letters + 36

private theorem step_budget_le {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) (j : Fin m) :
    let n := (trialList (gridSelection u W D) j).length
    let q := letters
    22 + (20 * (n * q) + ((17 * n + 11) * q + 14 * n) + 11 + 1) ≤ budget m - 2 := by
  intro n q
  have hn : n ≤ 22 * q * m := by
    change (trialList _ _).length ≤ _
    rw [trialList_length]
    calc
      _ ≤ letters * (22 * m) := Nat.mul_le_mul_left _ (gridAdjacent_length_le hu D j)
      _ = _ := by dsimp only [q]; ring
  have he : 22 + (20 * (n * q) + ((17 * n + 11) * q + 14 * n) + 11 + 1) =
      (37 * q + 14) * n + 11 * q + 34 := by ring
  rw [he]
  have hle := Nat.mul_le_mul_left (37 * q + 14) hn
  have hb : budget m - 2 = (37 * q + 14) * (22 * q * m) + 11 * q + 34 := by
    unfold budget
    change (37 * q + 14) * (22 * q * m) + 11 * q + 36 - 2 = _
    omega
  rw [hb]
  omega

private theorem depth_injective : Function.Injective depthBank := Fin.castLE_injective (by decide)

private theorem depth_ne {r : Fin 46} (hr : 35 ≤ r.val) (i : Fin 35) : depthBank i ≠ r :=
  fun h => by have hn := congrArg Fin.val h; change i.val = r.val at hn; omega

/-- Run the complete greedy choice for one depth, including loading its
header and advancing the outer loop index. -/
theorem exec_step {m u W width head choices src sel : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (hwidth : scoreWordWidth m u < width) (scramble : List (Move m)) (j : Fin m)
    (assign : Fin m → Option EvenWires) (hp : assign j = none) (rank : EvenWires ≃ Fin letters)
    (alphabet : List EvenWires) (haLen : alphabet.length = letters) (haN : alphabet.Nodup)
    (hget : ∀ i : Fin alphabet.length, alphabet.get i = rank.symm (i.cast haLen))
    (x : Data 46) :
    let blocks := gridSelection u W D
    let xs := trialList blocks j
    let n := xs.length
    let q := letters
    let store := choices + j.val
    Registers x head choices q (2 ^ scoreWordWidth m u) →
    x.regs cursor = j.val →
    x.mem (head + 3 * j.val) = src →
    x.mem (head + 3 * j.val + 1) = sel →
    x.mem (head + 3 * j.val + 2) = n →
    Fits width (head + 3 * j.val + 2) → Fits width store → Fits width (j.val + 1) →
    Fits width (n * q) → Fits width (4 * n) →
    sel + 2 * (n * q) ≤ src → Fits width (DepthSelection.termBase src n q + 4) → Fits width q →
    (∀ i : Fin q, StaticTrial x.mem (DepthSelection.termBase src n i.val)
      (DepthSelection.selectorBase sel n i.val) u scramble j assign (rank.symm i) rank xs) →
    (∀ i < n * q, x.mem (sel + 2 * i) < src) →
    (∀ i < n * q, x.mem (src + 4 * i) < src ∧ x.mem (src + 4 * i) ≠ store) →
    (∀ i : Fin q, ∀ k : Fin n, let ec := xs.get k
      Fits width (ec.1.trial u scramble j assign (rank.symm i) ec.2).weight) →
    (∀ i < q, ∀ a < n, ∀ b < n, x.mem (DepthSelection.termBase src n i + 4 * a) =
      x.mem (DepthSelection.termBase src n i + 4 * b) → a = b) →
    ∃ y, ExecWithin width step x y (budget m - 2) ∧
      Registers y head choices q (2 ^ scoreWordWidth m u) ∧
      y.regs cursor = j.val + 1 ∧ y.regs limit = x.regs limit ∧
      ∃ i : Fin q, y.mem store = i.val ∧ rank.symm i = choose u scramble blocks j assign alphabet ∧
        (∀ k : Fin n, let ec := xs.get k
          y.mem (x.mem (DepthSelection.termBase src n i.val + 4 * k.val)) =
            product ec.1.stage scramble ec.1.rows ec.1.column
              (Function.update assign j (some (rank.symm i))) ec.2) ∧
        ∀ addr, addr ≠ store → (∀ k < n, addr ≠ x.mem (DepthSelection.termBase src n i.val + 4 * k)) →
          (∀ t < n * q, addr ≠ src + 4 * t + 3) → y.mem addr = x.mem addr := by
  intro blocks xs n q store hr hc hsrc hsel hn ha haStore hj hcount hstride hsep hspace hq
    hStatic hChoices hCache hFit hDistinct
  obtain ⟨a, he, haMem, hReady, haRegs, haCur, haLim⟩ :=
    DepthHeaders.exec x hr hc hsrc hsel hn ha haStore hcount hstride
  let d := a.comap depthBank
  have hmem : d.mem = x.mem := haMem
  obtain ⟨b, hb, ⟨i, hbstore, hbChoice, hbProd, hbFrame⟩, hbRegs⟩ :=
    ExecWithin.rename_post depth_injective
      (DepthSelection.exec hu D hwidth scramble j assign hp rank alphabet haLen haN hget d
        hReady.weights hReady.weightStart hReady.scan hReady.scanStart hReady.scanSource hReady.scanCeiling
        hReady.saveRank hsep hspace hq (by rwa [hmem]) (by rwa [hmem]) (by rwa [hmem])
        hFit (by rwa [hmem]))
  have houter (r : Fin 46) (hr : 35 ≤ r.val) : b.regs r = a.regs r := hbRegs _ (depth_ne hr)
  have hbCur := (houter cursor (by decide)).trans haCur
  have hbOne := (houter one (by decide)).trans haRegs.constOne
  let y := b.set cursor (j.val + 1)
  have hy : ExecWithin width advance b y 1 := by
    unfold advance
    ram_eval [y, hbCur, hbOne, hj]
  have htime := he.seq (hb.seq hy)
  have hstep : ExecWithin width step x y (budget m - 2) :=
    htime.mono (step_budget_le hu D j)
  have hframe (r : Fin 46) (hr : 35 ≤ r.val) (hne : r ≠ cursor) : y.regs r = a.regs r := by
    simp only [y, Data.set_regs, Function.update_of_ne hne, houter r hr]
  refine ⟨y, hstep, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp [y],
    (hframe limit (by decide) (by decide)).trans haLim, i, hbstore, hbChoice, ?_, ?_⟩
  · exact (hframe headers (by decide) (by decide)).trans haRegs.headerBase
  · exact (hframe ranks (by decide) (by decide)).trans haRegs.rankBase
  · exact (hframe DepthHeaders.alphabet (by decide) (by decide)).trans haRegs.alphabetSize
  · exact (hframe ceiling (by decide) (by decide)).trans haRegs.costCap
  · exact (hframe one (by decide) (by decide)).trans haRegs.constOne
  · exact (hframe two (by decide) (by decide)).trans haRegs.constTwo
  · exact (hframe three (by decide) (by decide)).trans haRegs.constThree
  · exact (hframe four (by decide) (by decide)).trans haRegs.constFour
  · simpa only [y, Data.set_mem, Data.comap_mem, hmem, n, xs, blocks] using hbProd
  · simpa only [y, Data.set_mem, Data.comap_mem, hmem, n, xs, blocks, store, q] using hbFrame

/-- The cache retains one product per event and possible column choice. -/
def CacheProducts {m : ℕ} (mem : ℕ → ℕ) (address : Entry m × EvenWires → ℕ)
    (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (assign : Fin m → Option EvenWires) : Prop :=
  ∀ e ∈ entries blocks, ∀ c : EvenWires,
    mem (address (e, c)) = product e.stage scramble e.rows e.column assign c

def CacheDistinct {m : ℕ} (blocks : List (SelectionBlock m)) (address : Entry m × EvenWires → ℕ) : Prop :=
  ∀ {a b : Entry m × EvenWires}, a.1 ∈ entries blocks → b.1 ∈ entries blocks →
    address a = address b → a = b

theorem get_trial_entry {m : ℕ} (blocks : List (SelectionBlock m)) (j : Fin m)
    (k : Fin (trialList blocks j).length) : ((trialList blocks j).get k).1 ∈ entries blocks := by
  have hk : (trialList blocks j).get k ∈ trialList blocks j := List.get_mem ..
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hk
  obtain ⟨c, _, h⟩ := List.mem_map.mp hc
  exact (congrArg Prod.fst h) ▸ List.mem_of_mem_filter he

theorem cacheProducts_update {m : ℕ} (before after : ℕ → ℕ)
    (address : Entry m × EvenWires → ℕ)
    (scramble : List (Move m)) (blocks : List (SelectionBlock m)) (hinj : CacheDistinct blocks address)
    (assign : Fin m → Option EvenWires) (j : Fin m) (a : EvenWires)
    (hc : CacheProducts before address scramble blocks assign)
    (hwrite : ∀ k : Fin (trialList blocks j).length,
      let ec := (trialList blocks j).get k
      after (address ec) = product ec.1.stage scramble ec.1.rows ec.1.column
        (Function.update assign j (some a)) ec.2)
    (hframe : ∀ e ∈ entries blocks, ∀ c : EvenWires,
      (∀ k : Fin (trialList blocks j).length, address (e, c) ≠ address ((trialList blocks j).get k)) →
      after (address (e, c)) = before (address (e, c))) :
    CacheProducts after address scramble blocks (Function.update assign j (some a)) := by
  intro e he c
  by_cases ht : e.touched j = true
  · have hin : (e, c) ∈ trialList blocks j := by
      apply List.mem_flatMap.mpr
      refine ⟨e, List.mem_filter.mpr ⟨he, ht⟩, List.mem_map.mpr ⟨c, ?_, rfl⟩⟩
      exact Finset.mem_toList.mpr (Finset.mem_univ _)
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hin
    have h : (trialList blocks j).get ⟨k, hk⟩ = (e, c) := he
    simpa only [h] using hwrite ⟨k, hk⟩
  · have hf (k : Fin (trialList blocks j).length) :
        address (e, c) ≠ address ((trialList blocks j).get k) := by
      intro hp
      have hget := hinj he (get_trial_entry blocks j k) hp
      have hm : (e, c) ∈ trialList blocks j := hget.symm ▸ List.get_mem ..
      obtain ⟨b, hb, hmem⟩ := List.mem_flatMap.mp hm
      obtain ⟨z, _, he'⟩ := List.mem_map.mp hmem
      have h := congrArg Prod.fst he'
      change b = e at h
      exact ht (h ▸ (List.mem_filter.mp hb).2)
    rw [hframe e he c hf, hc e he c]
    apply Finset.prod_congr rfl
    intro r hr
    have hn : r ≠ j := by
      rintro rfl
      exact ht (by simp [Entry.touched, hr])
    rw [Function.update_of_ne hn]

end Rubik.Cube.Slotnet61.IntegerScores.DepthPass
