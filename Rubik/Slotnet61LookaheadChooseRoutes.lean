module

public import Rubik.Slotnet61LookaheadSelectorInit
public import Rubik.Slotnet61LookaheadRouteRAM
public import Rubik.Slotnet61ChooseRoutesRAM
import all Rubik.Slotnet61ChooseRoutesRAM
import Mathlib.Tactic

/-! Compute the lookahead depth choices and the refined route masks. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.ChooseRoutes

open Cslib.WordRAM IntegerScores DepthPass
open Rubik.Cube.Slotnet61.ChooseRoutesRAM (initBank greedyBank routeBank init_inj greedy_inj route_inj)

attribute [local irreducible] letters
variable {m : ℕ}

def code : Code .standard 116 :=
  .seq (DepthPass.SelectorInit.code.rename initBank)
    (.seq (DepthPass.code.rename greedyBank) (RoutePass.code.rename routeBank))

/-- The geometry and all unset products are known before reading the cube. -/
structure GeometryMemory (l : Layout m) (bs : List (SelectionBlock m)) (mem : ℕ → ℕ) : Prop where
  header : ∀ j : Fin m, mem (l.header + 3 * j.val) = l.terms j ∧
    mem (l.header + 3 * j.val + 1) = l.selectors j ∧
    mem (l.header + 3 * j.val + 2) = termCount bs j
  fixed : ∀ i : Fin letters, mem (l.fixedRanks + i.val) = i.val
  unsetRanks : ∀ j : Fin m, mem (l.ranks + j.val) = letters
  cache : ∀ policy scramble, Sweep.CacheProducts mem l.cache policy scramble bs (fun _ => none)

private theorem copy_cache {mem memory : ℕ → ℕ} (address : Entry m × EvenWires → ℕ)
    (policy : RoutingPolicy) (scramble : List (Move m)) (bs : List (SelectionBlock m))
    (hf : ∀ e c, memory (address (e, c)) = mem (address (e, c)))
    (h : Sweep.CacheProducts mem address policy scramble bs (fun _ => none)) :
    Sweep.CacheProducts memory address policy scramble bs (fun _ => none) := by
  unfold Sweep.CacheProducts at h ⊢
  intro e he c
  rw [hf e c]
  exact h e he c

theorem GeometryMemory.install {u floor : ℕ} (l : Layout m) (bs : List (SelectionBlock m))
    (rank : EvenWires ≃ Fin letters) {mem memory : ℕ → ℕ} (policy : RoutingPolicy) (scramble : List (Move m))
    (hg : GeometryMemory l bs mem) (hf : ∀ addr < floor, memory addr = mem addr)
    (hs : ∀ j, Sweep.StaticWords l bs memory u policy scramble rank j)
    (hheader : l.header + 3 * m ≤ floor) (hrank : l.ranks + m ≤ floor)
    (hfixed : l.fixedRanks + letters ≤ floor) (hcache : ∀ e c, l.cache (e, c) < floor) :
    Sweep.Memory l bs memory u policy scramble rank 0 (fun _ => none) := by
  have hprev : Sweep.CacheProducts mem l.cache policy scramble bs (fun _ => none) := hg.cache policy scramble
  have hwell : ∀ e : Entry m, ∀ c : EvenWires, memory (l.cache (e, c)) = mem (l.cache (e, c)) :=
    fun e c => hf (l.cache (e, c)) (hcache e c)
  have hnew : Sweep.CacheProducts memory l.cache policy scramble bs (fun _ => none) :=
    copy_cache l.cache policy scramble bs hwell hprev
  have hhead' (j : Fin m) : memory (l.header + 3 * j.val) = l.terms j ∧
      memory (l.header + 3 * j.val + 1) = l.selectors j ∧
      memory (l.header + 3 * j.val + 2) = termCount bs j := by
    obtain ⟨h₀, h₁, h₂⟩ := hg.header j
    have h : l.header + 3 * j.val + 2 < floor := by have := j.isLt; omega
    exact ⟨(hf (l.header + 3 * j.val) (by omega)).trans h₀,
      (hf (l.header + 3 * j.val + 1) (by omega)).trans h₁, (hf _ h).trans h₂⟩
  have hfixed' (r : Fin letters) : memory (l.fixedRanks + r.val) = r.val :=
    (hf (l.fixedRanks + r.val) ((Nat.add_lt_add_left r.isLt l.fixedRanks).trans_le hfixed)).trans (hg.fixed r)
  have hranks' (j : Fin m) : memory (l.ranks + j.val) = letters :=
    (hf (l.ranks + j.val) ((Nat.add_lt_add_left j.isLt l.ranks).trans_le hrank)).trans (hg.unsetRanks j)
  exact Sweep.initialMemory l bs memory u policy scramble rank hhead' hfixed' hranks' hnew hs

theorem GeometryMemory.start {u origin : ℕ} (bs : List (SelectionBlock m))
    (rank : EvenWires ≃ Fin letters) {mem memory : ℕ → ℕ} (policy : RoutingPolicy) (scramble : List (Move m))
    (hg : GeometryMemory (SelectorLayout.layout origin rank) bs mem)
    (hf : SelectorInit.Frame origin m mem memory)
    (hs : ∀ j, Sweep.StaticWords (SelectorLayout.layout origin rank) bs memory u policy scramble rank j) :
    Sweep.Memory (SelectorLayout.layout origin rank) bs memory u policy scramble rank 0 (fun _ => none) := by
  let l := SelectorLayout.layout (m := m) origin rank
  have hfixed : l.fixedRanks + letters ≤ selectorStart origin m := by
    change origin + 4 * m + letters ≤ selectorStart origin m
    exact Nat.le_add_right (origin + 4 * m + letters) (61 * m * m * letters)
  refine GeometryMemory.install l bs rank policy scramble hg (fun a ha => hf a (.inl ha)) hs ?_ ?_ hfixed ?_
  · apply Nat.le_trans _ hfixed
    change origin + 3 * m ≤ origin + 4 * m + letters
    omega
  · apply Nat.le_trans _ hfixed
    change origin + 3 * m + m ≤ origin + 4 * m + letters
    omega
  · intro e c
    exact Nat.add_lt_add_left (cacheIndex_lt rank e c) _

def time (m : ℕ) : ℕ := SelectorInit.initTime m + (Sweep.budget m * m + 2) + (204 * m ^ 2 + 2)

theorem time_le (m : ℕ) :
    time m ≤ ((30744 * letters ^ 2 + (37 * letters + 14) * (122 * letters) + 204) +
      (11 * letters + 36) + 6) * (m + 1) ^ 2 := by
  let A := 30744 * letters ^ 2 + (37 * letters + 14) * (122 * letters) + 204
  let B := 11 * letters + 36
  have ht : time m = A * m ^ 2 + B * m + 6 := by
    unfold time SelectorInit.initTime Sweep.budget A B
    ring
  have h₂ := Nat.pow_le_pow_left (Nat.le_succ m) 2
  have hs : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h₁ : m ≤ (m + 1) ^ 2 := (Nat.le_succ _).trans
    (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rw [ht]
  calc
    _ ≤ A * (m + 1) ^ 2 + B * (m + 1) ^ 2 + 6 * (m + 1) ^ 2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₂) (Nat.mul_le_mul_left _ h₁))
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 6 hs)
    _ = _ := by change _ = (A + B + 6) * _; ring

structure Registers (x : Data 116) (l : Layout m) (bs : List (SelectionBlock m))
    (u raw rareTable desc route table : ℕ) : Prop where
  initCursor : (x.comap initBank).regs DepthPass.SelectorInit.cursor = desc
  initLimit : (x.comap initBank).regs DepthPass.SelectorInit.limit =
    desc + (DepthPass.SelectorInit.indices bs).length * DepthPass.SelectorInit.registers.length
  initOne : (x.comap initBank).regs DepthPass.SelectorInit.one = 1
  greedy : DepthHeaders.Registers (x.comap greedyBank) l.header l.ranks letters (Scores.ceiling m u)
  greedyCursor : (x.comap greedyBank).regs DepthHeaders.cursor = 0
  greedyLimit : (x.comap greedyBank).regs DepthHeaders.limit = m
  mask : RoutePass.Registers (x.comap routeBank) m raw l.ranks route table
  maskCursor : (x.comap routeBank).regs RoutePass.cursor = 0

structure Addresses (width m raw rareTable desc origin route table count : ℕ) : Prop where
  rawBelow : raw + 24 * (m * m) ≤ origin
  rareBelow : rareTable + OrbitLookup.tableLength ≤ origin
  tableBelow : table + OrbitLookup.tableLength ≤ origin
  descriptorsBelow : desc + count * DepthPass.SelectorInit.registers.length ≤ origin
  selectorFits : Fits width (SelectorLayout.wordLimit origin m)
  rankBelow : origin + 4 * m ≤ route
  outputFits : Fits width (route + m * m)

/-- The three passes initialize the trials, make the deterministic choices,
and compute the route mask of each ordered pair. -/
theorem exec {u W width raw rareTable origin desc route table : ℕ}
    (hu : 0 < u) (D : Finset (Fin m)) (policy : RoutingPolicy) (scramble : List (Move m))
    (rank : EvenWires ≃ Fin letters) (x : Data 116)
    (hr : Registers x (SelectorLayout.layout origin rank) (blocks u W D) u raw rareTable desc route table)
    (ha : Addresses width m raw rareTable desc origin route table (DepthPass.SelectorInit.indices (blocks u W D)).length)
    (hwidth : Scores.wordWidth m u ≤ width)
    (hcolors : CenterPlanRAM.InputColors raw (execute scramble solved) x.mem)
    (htable : ∀ i < OrbitLookup.tableLength, x.mem (table + i) = RouteRAM.table policy rank.symm i)
    (hrare : ∀ i < OrbitLookup.tableLength, x.mem (rareTable + i) = TrialRecord.table policy rank.symm i)
    (hgeom : GeometryMemory (SelectorLayout.layout origin rank) (blocks u W D) x.mem)
    (hdesc : ∀ k : Fin (DepthPass.SelectorInit.indices (blocks u W D)).length,
      Block.HoldsList (desc + k.val * DepthPass.SelectorInit.registers.length)
        ((SelectorInit.fields u raw rareTable origin rank
          ((DepthPass.SelectorInit.indices (blocks u W D)).get k)).map Prod.snd) x.mem) :
    let bs := blocks u W D
    let choice := Selection.chooseRows policy u scramble (events u W D) (DepthSelection.alphabetList rank)
    ∃ y, ExecWithin width code x y (time m) ∧
      (∀ j : Fin m, y.mem ((SelectorLayout.layout (m := m) origin rank).ranks + j.val) = (rank (choice j)).val) ∧
      (∀ r c : Fin m, r ≠ c → ∀ i : Fin 61,
        (y.mem (route + (r.val * m + c.val))).testBit i.val =
          choicesFor policy (scramble ++ sampleRows choice) (refinedStageAt i) c.succ r.succ) ∧
      (∀ j < m * m, y.mem (route + j) < 2 ^ 61) ∧
      ∀ a < origin, y.mem a = x.mem a := by
  let bs := blocks u W D
  let l := SelectorLayout.layout (m := m) origin rank
  let choice := Selection.chooseRows policy u scramble (events u W D) (DepthSelection.alphabetList rank)
  have hL : origin ≤ selectorStart origin m := by unfold selectorStart cacheStart; omega
  have hS : origin ≤ SelectorLayout.wordLimit origin m := by unfold SelectorLayout.wordLimit SelectorLayout.termStart DepthPass.selectorStart cacheStart; omega
  have hsmall : 84 < width := by unfold Scores.wordWidth at hwidth; omega
  have hcolorFit : Fits width (6 ^ 24) := (show 6 ^ 24 < 2 ^ 84 by decide).trans
    (Nat.pow_lt_pow_right (by decide) hsmall)
  have hmaskFit : Fits width (2 ^ 61) := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨a, hai, ⟨hstatic, haFrame⟩, haRegs⟩ := ExecWithin.rename_post init_inj
    (SelectorInit.exec hu D rank policy scramble (x.comap initBank) hr.initCursor hr.initLimit hr.initOne
      hcolors hrare hdesc (ha.rawBelow.trans hL) (ha.rareBelow.trans hL) (ha.descriptorsBelow.trans hL)
      hcolorFit hmaskFit ha.selectorFits)
  have haMem : Sweep.Memory l bs a.mem u policy scramble rank 0 (fun _ => none) :=
    GeometryMemory.start bs rank policy scramble hgeom haFrame hstatic
  have hga : (a.comap greedyBank).regs = (x.comap greedyBank).regs := by
    funext r
    apply haRegs
    intro j he
    have h := congrArg Fin.val he
    have hj := j.isLt
    change j.val = 40 + r.val at h
    omega
  have hrg : DepthHeaders.Registers (a.comap greedyBank) l.header l.ranks letters
      (Scores.ceiling m u) := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hr.greedy
    constructor <;> rw [hga] <;> assumption
  obtain ⟨b, hbg, ⟨_, hchoice, hbFrame⟩, hbRegs⟩ := ExecWithin.rename_post greedy_inj
    (Sweep.exec hu D policy scramble rank l
      (SelectorLayout.layout_valid (W := W) hu D rank ha.selectorFits) hwidth (a.comap greedyBank) hrg
      (hga ▸ hr.greedyCursor) (hga ▸ hr.greedyLimit) haMem)
  have hf (addr : ℕ) (h : addr < origin) : b.mem addr = x.mem addr :=
    (hbFrame addr h).trans (haFrame addr (.inl (h.trans_le hL)))
  have hm : CenterPlanRAM.InputColors raw (execute scramble solved) b.mem := by
    intro p hp i
    have hp' := Nat.mul_le_mul_left 24 (show p + 1 ≤ m * m from hp)
    rw [Nat.mul_succ] at hp'
    have hi := i.isLt
    have hb := ha.rawBelow
    rw [hf (raw + 24 * p + i.val) (by omega)]
    exact hcolors p hp i
  have ht (j : ℕ) (hj : j < OrbitLookup.tableLength) : b.mem (table + j) = RouteRAM.table policy rank.symm j := by
    have ht' := ha.tableBelow
    rw [hf (table + j) (by omega), htable _ hj]
  have hab : (b.comap routeBank).regs = (x.comap routeBank).regs := by
    funext r
    have h₀ : b.regs (routeBank r) = a.regs (routeBank r) := by
      apply hbRegs
      intro k he
      have h := congrArg Fin.val he
      have hk := k.isLt
      change 40 + k.val = 86 + r.val at h
      omega
    have h₁ : a.regs (routeBank r) = x.regs (routeBank r) := by
      apply haRegs
      intro k he
      have h := congrArg Fin.val he
      have hk := k.isLt
      change k.val = 86 + r.val at h
      omega
    exact h₀.trans h₁
  have hrb : RoutePass.Registers (b.comap routeBank) m raw l.ranks route table := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hr.mask
    constructor <;> rw [hab] <;> assumption
  have hRoute : origin ≤ route := (Nat.le_add_right ..).trans ha.rankBelow
  have hRanks : l.ranks + m ≤ route := by
    change origin + 3 * m + m ≤ route
    have h := ha.rankBelow
    omega
  let sample := rank ∘ choice
  obtain ⟨y, hyr, ⟨hbit, hdata, hyFrame⟩, _⟩ := ExecWithin.rename_post route_inj
    (RouteRAM.exec policy scramble rank.symm sample (b.comap routeBank) hrb (hab ▸ hr.maskCursor)
      (ha.rawBelow.trans hRoute) hRanks (.inl (ha.tableBelow.trans hRoute))
      (ha.selectorFits.of_le (ha.tableBelow.trans hS)) ha.outputFits hm hchoice ht)
  have he : rank.symm ∘ sample = choice := funext fun j => rank.symm_apply_apply (choice j)
  refine ⟨y, (hai.seq (hbg.seq hyr)).mono (by unfold time; omega), ?_, ?_, hdata, ?_⟩
  · intro j
    change y.mem (l.ranks + j.val) = (rank (choice j)).val
    have hj := j.isLt
    exact (hyFrame _ (.inl (by omega))).trans (hchoice j)
  · intro r c hne i
    change (y.mem (route + (r.val * m + c.val))).testBit i.val =
      choicesFor policy (scramble ++ sampleRows choice) (refinedStageAt i) c.succ r.succ
    rw [← he]
    exact hbit r c hne i
  · intro t ht
    exact (hyFrame _ (.inl (ht.trans_le hRoute))).trans (hf t ht)

end Rubik.Cube.Slotnet61.Lookahead.ChooseRoutes
