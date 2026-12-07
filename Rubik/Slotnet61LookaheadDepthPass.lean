module

public import Rubik.Slotnet61LookaheadDepthRAM
public import Rubik.Slotnet61DepthPass
import Mathlib.Tactic

/-! Load the headers for lookahead trials and preserve their live cache. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Sweep

open Cslib.WordRAM IntegerScores IntegerScores.DepthHeaders IntegerScores.DepthPass Scores

def budget (m : ℕ) : ℕ :=
  (37 * letters + 14) * (122 * letters * m) + 11 * letters + 36

private theorem step_budget_le {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) (j : Fin m) :
    let n := (trialList (blocks u W D) j).length
    let q := letters
    22 + (20 * (n * q) + ((17 * n + 11) * q + 14 * n) + 11 + 1) ≤ budget m - 2 := by
  intro n q
  have hn : n ≤ 122 * q * m := by
    change (trialList _ _).length ≤ _
    rw [trialList_length]
    calc
      _ ≤ letters * (122 * m) := Nat.mul_le_mul_left _ (adjacent_length_le hu D j)
      _ = _ := by dsimp only [q]; ring
  have he : 22 + (20 * (n * q) + ((17 * n + 11) * q + 14 * n) + 11 + 1) =
      (37 * q + 14) * n + 11 * q + 34 := by ring
  rw [he]
  have hle := Nat.mul_le_mul_left (37 * q + 14) hn
  have hb : budget m - 2 = (37 * q + 14) * (122 * q * m) + 11 * q + 34 := by
    unfold budget
    change (37 * q + 14) * (122 * q * m) + 11 * q + 36 - 2 = _
    omega
  rw [hb]
  omega

private theorem depth_injective : Function.Injective depthBank := Fin.castLE_injective (by decide)

private theorem depth_ne {r : Fin 46} (hr : 35 ≤ r.val) (i : Fin 35) : depthBank i ≠ r :=
  fun h => by have hn := congrArg Fin.val h; change i.val = r.val at hn; omega

/-- Run the complete greedy choice for one depth, including loading its
header and advancing the outer loop index. -/
theorem exec_step {m u W width head choices src sel : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (hwidth : Scores.wordWidth m u ≤ width) (policy : RoutingPolicy) (scramble : List (Move m)) (j : Fin m)
    (assign : Fin m → Option EvenWires) (hp : assign j = none) (rank : EvenWires ≃ Fin letters)
    (x : Data 46) :
    let bs := blocks u W D
    let xs := trialList bs j
    let n := xs.length
    let q := letters
    let store := choices + j.val
    Registers x head choices q (Scores.ceiling m u) →
    x.regs cursor = j.val →
    x.mem (head + 3 * j.val) = src →
    x.mem (head + 3 * j.val + 1) = sel →
    x.mem (head + 3 * j.val + 2) = n →
    Fits width (head + 3 * j.val + 2) → Fits width store → Fits width (j.val + 1) →
    Fits width (n * q) → Fits width (4 * n) →
    sel + 2 * (n * q) ≤ src → Fits width (DepthSelection.termBase src n q + 4) → Fits width q →
    (∀ (i : Fin q) (k : Fin n),
      let (e, c) := xs.get k
      StaticRecord x.mem (DepthSelection.termBase src n i.val + 4 * k.val)
        (DepthSelection.selectorBase sel n i.val + 2 * k.val) e policy u scramble j assign (rank.symm i) c rank) →
    (∀ i < n * q, x.mem (sel + 2 * i) < src) →
    (∀ i < n * q, x.mem (src + 4 * i) < src ∧ x.mem (src + 4 * i) ≠ store) →
    (∀ i < q, ∀ a < n, ∀ b < n, x.mem (DepthSelection.termBase src n i + 4 * a) =
      x.mem (DepthSelection.termBase src n i + 4 * b) → a = b) →
    ∃ y, ExecWithin width DepthPass.step x y (budget m - 2) ∧
      Registers y head choices q (Scores.ceiling m u) ∧
      y.regs cursor = j.val + 1 ∧ y.regs limit = x.regs limit ∧
      ∃ i : Fin q, y.mem store = i.val ∧ rank.symm i =
        ColumnConditionalExpectation.bestChoice (DepthSelection.alphabetList rank) 1
          ((events u W D).map fun e => e.event policy u scramble) assign j ∧
        (∀ k : Fin n, let ec := xs.get k
          y.mem (x.mem (DepthSelection.termBase src n i.val + 4 * k.val)) =
            Scores.product (entryColumn ec.1) policy scramble
              (Function.update assign j (some (rank.symm i))) ec.2) ∧
        ∀ addr, addr ≠ store → (∀ k < n, addr ≠ x.mem (DepthSelection.termBase src n i.val + 4 * k)) →
          (∀ t < n * q, addr ≠ src + 4 * t + 3) → y.mem addr = x.mem addr := by
  intro bs xs n q store hr hc hsrc hsel hn ha haStore hj hcount hstride hsep hspace hq
    hStatic hChoices hCache hDistinct
  obtain ⟨a, he, haMem, hReady, haRegs, haCur, haLim⟩ :=
    DepthHeaders.exec x hr hc hsrc hsel hn ha haStore hcount hstride
  let d := a.comap depthBank
  have hmem : d.mem = x.mem := haMem
  obtain ⟨b, hb, ⟨i, hbstore, hbChoice, hbProd, hbFrame⟩, hbRegs⟩ :=
    ExecWithin.rename_post depth_injective
      (execDepth hu D hwidth policy scramble j assign hp rank d
        hReady.weights hReady.weightStart hReady.scan hReady.scanStart hReady.scanSource hReady.scanCeiling
        hReady.saveRank hsep hspace hq (by rwa [hmem]) (by rwa [hmem]) (by rwa [hmem])
        (by rwa [hmem]))
  have houter (r : Fin 46) (hr : 35 ≤ r.val) : b.regs r = a.regs r := hbRegs _ (depth_ne hr)
  have hbCur := (houter cursor (by decide)).trans haCur
  have hbOne := (houter one (by decide)).trans haRegs.constOne
  let y := b.set cursor (j.val + 1)
  have hy : ExecWithin width DepthPass.advance b y 1 := by
    unfold DepthPass.advance
    ram_eval [y, hbCur, hbOne, hj]
  have htime := he.seq (hb.seq hy)
  have hstep : ExecWithin width DepthPass.step x y (budget m - 2) :=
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
  · simpa only [y, Data.set_mem, Data.comap_mem, hmem, n, xs, bs] using hbProd
  · simpa only [y, Data.set_mem, Data.comap_mem, hmem, n, xs, bs, store, q] using hbFrame

/-- The cache retains one product per event and possible column choice. -/
def CacheProducts {m : ℕ} (mem : ℕ → ℕ) (address : Entry m × EvenWires → ℕ)
    (policy : RoutingPolicy) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (assign : Fin m → Option EvenWires) : Prop :=
  ∀ e ∈ entries blocks, ∀ c : EvenWires,
    mem (address (e, c)) = Scores.product (entryColumn e) policy scramble assign c

theorem cacheProducts_update {m : ℕ} (before after : ℕ → ℕ)
    (address : Entry m × EvenWires → ℕ)
    (policy : RoutingPolicy) (scramble : List (Move m)) (blocks : List (SelectionBlock m)) (hinj : CacheDistinct blocks address)
    (assign : Fin m → Option EvenWires) (j : Fin m) (a : EvenWires)
    (hc : CacheProducts before address policy scramble blocks assign)
    (hwrite : ∀ k : Fin (trialList blocks j).length,
      let ec := (trialList blocks j).get k
      after (address ec) = Scores.product (entryColumn ec.1) policy scramble
        (Function.update assign j (some a)) ec.2)
    (hframe : ∀ e ∈ entries blocks, ∀ c : EvenWires,
      (∀ k : Fin (trialList blocks j).length, address (e, c) ≠ address ((trialList blocks j).get k)) →
      after (address (e, c)) = before (address (e, c))) :
    CacheProducts after address policy scramble blocks (Function.update assign j (some a)) := by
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
    unfold Scores.product
    apply Finset.prod_congr rfl
    intro r hr
    have hn : r ≠ j := by
      rintro rfl
      exact ht (by simp [Entry.touched, show r ∈ e.rows from hr])
    rw [Function.update_of_ne hn]

end Rubik.Cube.Slotnet61.Lookahead.Sweep
