module

public import Rubik.Slotnet61SelectorInit
public import Rubik.Slotnet61WeightTable
public import Rubik.Slotnet61RoutePass
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Compute the greedy depth choices and the route masks from corrected colors. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.ChooseRoutesRAM

open Cslib.WordRAM IntegerScores DepthPass

attribute [local irreducible] letters

variable {m : ℕ}

def initBank (r : Fin 40) : Fin 116 := Fin.castLE (by decide) r
def greedyBank (r : Fin 46) : Fin 116 := Fin.castLE (by decide) (Fin.natAdd 40 r)
def routeBank (r : Fin 30) : Fin 116 := Fin.natAdd 86 r

def code : Code .standard 116 :=
  .seq (SelectorInit.code.rename initBank)
    (.seq (DepthPass.code.rename greedyBank) (RoutePass.code.rename routeBank))

private theorem init_inj : Function.Injective initBank := Fin.castLE_injective (by decide)

private theorem greedy_inj : Function.Injective greedyBank := by
  intro a b h
  have h' := congrArg Fin.val h
  change 40 + a.val = 40 + b.val at h'
  exact Fin.ext (Nat.add_left_cancel h')

private theorem route_inj : Function.Injective routeBank := by
  intro a b h
  have h' := congrArg Fin.val h
  change 86 + a.val = 86 + b.val at h'
  exact Fin.ext (Nat.add_left_cancel h')

/-- The geometry and all unset products are known before reading the cube. -/
structure GeometryMemory (l : Layout m) (bs : List (SelectionBlock m)) (mem : ℕ → ℕ) : Prop where
  header : ∀ j : Fin m, mem (l.header + 3 * j.val) = l.terms j ∧
    mem (l.header + 3 * j.val + 1) = l.selectors j ∧
    mem (l.header + 3 * j.val + 2) = termCount bs j
  fixed : ∀ i : Fin letters, mem (l.fixedRanks + i.val) = i.val
  unsetRanks : ∀ j : Fin m, mem (l.ranks + j.val) = letters
  cache : ∀ scramble : List (Move m), CacheProducts mem l.cache scramble bs (fun _ => none)

private theorem copy_cache {mem memory : ℕ → ℕ} (address : Entry m × EvenWires → ℕ)
    (scramble : List (Move m)) (bs : List (SelectionBlock m))
    (hf : ∀ e c, memory (address (e, c)) = mem (address (e, c)))
    (h : CacheProducts mem address scramble bs (fun _ => none)) :
    CacheProducts memory address scramble bs (fun _ => none) := by
  unfold CacheProducts at h ⊢
  intro e he c
  rw [hf e c]
  exact h e he c

theorem GeometryMemory.install {u floor : ℕ} (l : Layout m) (bs : List (SelectionBlock m))
    (rank : EvenWires ≃ Fin letters) {mem memory : ℕ → ℕ} (scramble : List (Move m))
    (hg : GeometryMemory l bs mem) (hf : ∀ addr < floor, memory addr = mem addr)
    (hs : ∀ j, l.StaticWords bs memory u scramble rank j)
    (hheader : l.header + 3 * m ≤ floor) (hrank : l.ranks + m ≤ floor)
    (hfixed : l.fixedRanks + letters ≤ floor) (hcache : ∀ e c, l.cache (e, c) < floor) :
    l.Memory bs memory u scramble rank 0 (fun _ => none) := by
  have hprev : CacheProducts mem l.cache scramble bs (fun _ => none) := hg.cache scramble
  have hwell : ∀ e : Entry m, ∀ c : EvenWires, memory (l.cache (e, c)) = mem (l.cache (e, c)) :=
    fun e c => hf (l.cache (e, c)) (hcache e c)
  have hnew : CacheProducts memory l.cache scramble bs (fun _ => none) :=
    copy_cache l.cache scramble bs hwell hprev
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
  exact Layout.initialMemory l bs memory u scramble rank hhead' hfixed' hranks' hnew hs

theorem GeometryMemory.start {u origin : ℕ} (bs : List (SelectionBlock m))
    (rank : EvenWires ≃ Fin letters) {mem memory : ℕ → ℕ} (scramble : List (Move m))
    (hg : GeometryMemory (layout origin rank) bs mem)
    (hf : SelectorInit.Frame origin m mem memory)
    (hs : ∀ j, (layout origin rank).StaticWords bs memory u scramble rank j) :
    (layout origin rank).Memory bs memory u scramble rank 0 (fun _ => none) := by
  let l := layout (m := m) origin rank
  have hfixed : l.fixedRanks + letters ≤ selectorStart origin m := by
    change origin + 4 * m + letters ≤ selectorStart origin m
    exact Nat.le_add_right (origin + 4 * m + letters) (61 * m * m * letters)
  refine GeometryMemory.install l bs rank scramble hg (fun a ha => hf a (.inl ha)) hs ?_ ?_ hfixed ?_
  · apply Nat.le_trans _ hfixed
    change origin + 3 * m ≤ origin + 4 * m + letters
    omega
  · apply Nat.le_trans _ hfixed
    change origin + 3 * m + m ≤ origin + 4 * m + letters
    omega
  · intro e c
    exact Nat.add_lt_add_left (cacheIndex_lt rank e c) _

def time (m : ℕ) : ℕ := SelectorInit.initTime m + (DepthPass.budget m * m + 2) + (204 * m ^ 2 + 2)

theorem time_le (m : ℕ) :
    time m ≤ (1512 * letters ^ 2 + sweepTimeConstant + 208) * (m + 1) ^ 2 := by
  have hsq : m ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) _
  have hp : 0 < (m + 1) ^ 2 := pow_pos (Nat.succ_pos _) _
  have h₀ := Nat.mul_le_mul_left (1512 * letters ^ 2) hsq
  have h₁ := budget_le m
  have h₂ := Nat.mul_le_mul_left 204 hsq
  have h₃ := Nat.le_mul_of_pos_right 4 hp
  calc
    _ ≤ (1512 * letters ^ 2) * (m + 1) ^ 2 + sweepTimeConstant * (m + 1) ^ 2 +
        204 * (m + 1) ^ 2 + 4 * (m + 1) ^ 2 := by
      unfold time SelectorInit.initTime
      omega
    _ = _ := by ring

structure Registers (x : Data 116) (l : Layout m) (bs : List (SelectionBlock m))
    (u raw table desc route : ℕ) : Prop where
  initCursor : (x.comap initBank).regs SelectorInit.cursor = desc
  initLimit : (x.comap initBank).regs SelectorInit.limit =
    desc + (SelectorInit.indices bs).length * SelectorInit.registers.length
  initOne : (x.comap initBank).regs SelectorInit.one = 1
  greedy : DepthHeaders.Registers (x.comap greedyBank) l.header l.ranks letters (2 ^ scoreWordWidth m u)
  greedyCursor : (x.comap greedyBank).regs DepthHeaders.cursor = 0
  greedyLimit : (x.comap greedyBank).regs DepthHeaders.limit = m
  mask : RoutePass.Registers (x.comap routeBank) m raw l.ranks route table
  maskCursor : (x.comap routeBank).regs RoutePass.cursor = 0

structure Addresses (width m raw table desc origin route count : ℕ) : Prop where
  rawBelow : raw + 24 * (m * m) ≤ origin
  tableBelow : table + OrbitLookup.tableLength ≤ origin
  descriptorsBelow : desc + count * SelectorInit.registers.length ≤ origin
  selectorFits : Fits width (wordLimit origin m)
  rankBelow : origin + 4 * m ≤ route
  outputFits : Fits width (route + m * m)

/-- The three passes initialize the trials, make the deterministic choices,
and compute the route mask of each ordered pair. -/
theorem exec {u W width raw table origin desc route : ℕ}
    (hu : 0 < u) (D : Finset (Fin m)) (scramble : List (Move m))
    (rank : EvenWires ≃ Fin letters) (alphabet : List EvenWires)
    (haLen : alphabet.length = letters) (haN : alphabet.Nodup)
    (hget : ∀ i : Fin alphabet.length, alphabet.get i = rank.symm (i.cast haLen)) (x : Data 116)
    (hr : Registers x (layout origin rank) (gridSelection u W D) u raw table desc route)
    (ha : Addresses width m raw table desc origin route (SelectorInit.indices (gridSelection u W D)).length)
    (hwidth : scoreWordWidth m u < width)
    (hcolors : CenterPlanRAM.InputColors raw (execute scramble solved) x.mem)
    (htable : ∀ i < OrbitLookup.tableLength, x.mem (table + i) = OrbitLookup.table rank.symm i)
    (hgeom : GeometryMemory (layout origin rank) (gridSelection u W D) x.mem)
    (hdesc : ∀ k : Fin (SelectorInit.indices (gridSelection u W D)).length,
      Block.HoldsList (desc + k.val * SelectorInit.registers.length)
        ((SelectorInit.fields u raw table origin rank
          ((SelectorInit.indices (gridSelection u W D)).get k)).map Prod.snd) x.mem) :
    let bs := gridSelection u W D
    let choice := assignment u scramble bs alphabet
    ∃ y, ExecWithin width code x y (time m) ∧
      (∀ j : Fin m, y.mem ((layout (m := m) origin rank).ranks + j.val) = (rank (choice j)).val) ∧
      (∀ r c : Fin m, r ≠ c → ∀ i : Fin 61,
        (y.mem (route + (r.val * m + c.val))).testBit i.val =
          choicesFor (scramble ++ sampleRows choice) (stageAt i) c.succ r.succ) ∧
      (∀ j < m * m, y.mem (route + j) < 2 ^ 61) ∧
      ∀ a < origin, y.mem a = x.mem a := by
  let bs := gridSelection u W D
  let l := layout (m := m) origin rank
  let choice := assignment u scramble bs alphabet
  have hL : origin ≤ selectorStart origin m := by unfold selectorStart cacheStart; omega
  have hS : origin ≤ wordLimit origin m := by unfold wordLimit termStart; omega
  have hsmall : 84 < width := by unfold scoreWordWidth at hwidth; omega
  have hcolorFit : Fits width (6 ^ 24) := (show 6 ^ 24 < 2 ^ 84 by decide).trans
    (Nat.pow_lt_pow_right (by decide) hsmall)
  have hmaskFit : Fits width (2 ^ 61) := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨a, hai, ⟨hstatic, haFrame⟩, haRegs⟩ := ExecWithin.rename_post init_inj
    (SelectorInit.exec hu D rank scramble (x.comap initBank) hr.initCursor hr.initLimit hr.initOne
      hcolors htable hdesc (ha.rawBelow.trans hL) (ha.tableBelow.trans hL) (ha.descriptorsBelow.trans hL)
      hcolorFit hmaskFit ha.selectorFits)
  have haMem : l.Memory bs a.mem u scramble rank 0 (fun _ => none) :=
    GeometryMemory.start bs rank scramble hgeom haFrame hstatic
  have hga : (a.comap greedyBank).regs = (x.comap greedyBank).regs := by
    funext r
    apply haRegs
    intro j he
    have h := congrArg Fin.val he
    have hj := j.isLt
    change j.val = 40 + r.val at h
    omega
  have hrg : DepthHeaders.Registers (a.comap greedyBank) l.header l.ranks letters
      (2 ^ scoreWordWidth m u) := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hr.greedy
    constructor <;> rw [hga] <;> assumption
  obtain ⟨b, hbg, ⟨_, hchoice, hbFrame⟩, hbRegs⟩ := ExecWithin.rename_post greedy_inj
    (DepthPass.exec hu D scramble rank alphabet haLen haN hget l
      (layout_valid (W := W) hu D rank ha.selectorFits) hwidth (a.comap greedyBank) hrg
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
  have ht (j : ℕ) (hj : j < OrbitLookup.tableLength) : b.mem (table + j) = OrbitLookup.table rank.symm j := by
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
    (RoutePass.exec_reachable scramble rank.symm sample (b.comap routeBank) hrb (hab ▸ hr.maskCursor)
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
      choicesFor (scramble ++ sampleRows choice) (stageAt i) c.succ r.succ
    rw [← he]
    exact hbit r c hne i
  · intro t ht
    exact (hyFrame _ (.inl (ht.trans_le hRoute))).trans (hf t ht)

end Rubik.Cube.Slotnet61.ChooseRoutesRAM
