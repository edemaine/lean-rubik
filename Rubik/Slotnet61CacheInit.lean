module

public import Rubik.Slotnet61SelectorLayout
public import Rubik.Slotnet61WeightTable
public import Rubik.WordRangeFill
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Initialize one event's cache from the shared table of unset products. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores.DepthPass.CacheInit

open Cslib.WordRAM

variable {m : ℕ}

def vectorBase (base : ℕ) (e : Entry m) : ℕ :=
  cacheStart base m + ((e.stage.val * m + (firstRow e).val) * m + e.column.val) * letters

theorem cache_eq (base : ℕ) (e : Entry m) (rank : EvenWires ≃ Fin letters) (c : EvenWires) :
    (layout base rank).cache (e, c) = vectorBase base e + (rank c).val := by
  simp only [layout, cacheIndex, vectorBase, Nat.add_assoc]

def bank (r : Fin 5) : Fin 9 := Fin.castLE (by decide) r

abbrev height : Fin 9 := 5
abbrev table : Fin 9 := 6
abbrev addr : Fin 9 := 7
abbrev two : Fin 9 := 8
abbrev first : Fin 9 := bank WordRangeFill.value

def loadProduct : Code .standard 9 := ram[
  addr ← two * height;
  addr ← table + addr;
  first ← *addr ]

def code : Code .standard 9 := .seq loadProduct (WordRangeFill.code.rename bank)

theorem exec {w base tab : ℕ} (e : Entry m) (rank : EvenWires ≃ Fin letters)
    (scramble : List (Move m)) (x : Data 9)
    (hr : x.regs height = e.rows.card) (ht : x.regs table = tab) (h2 : x.regs two = 2)
    (hc : (x.comap bank).regs WordRangeFill.cursor = vectorBase base e)
    (hl : (x.comap bank).regs WordRangeFill.limit = vectorBase base e + letters)
    (hd : (x.comap bank).regs WordRangeFill.increment = 0) (h1 : (x.comap bank).regs WordRangeFill.one = 1)
    (hval : x.mem (tab + 2 * e.rows.card) = unset e.stage ^ e.rows.card)
    (ha : Fits w (tab + 2 * e.rows.card)) (hmem : Fits w (vectorBase base e + letters))
    (hfit : Fits w (unset e.stage ^ e.rows.card)) :
    ∃ y, ExecWithin w code x y (5 * letters + 5) ∧
      (∀ c : EvenWires, y.mem ((layout base rank).cache (e, c)) =
        product e.stage scramble e.rows e.column (fun _ => none) c) ∧
      ∀ a, a < vectorBase base e ∨ vectorBase base e + letters ≤ a → y.mem a = x.mem a := by
  let a := (x.set addr (2 * e.rows.card)).set addr (tab + 2 * e.rows.card)
    |>.set first (unset e.stage ^ e.rows.card)
  have he : ExecWithin w loadProduct x a 3 := by
    have hl : Fits w (2 * e.rows.card) := ha.of_le (Nat.le_add_left ..)
    unfold loadProduct
    ram_eval [a, hr, ht, h2, hval, ha, hl]
  have hreg (j : Fin 5) (hj : j ≠ WordRangeFill.value) :
      (a.comap bank).regs j = (x.comap bank).regs j := by
    have hf : bank j ≠ first := fun h => hj (Fin.castLE_injective (by decide : 5 ≤ 9) h)
    have hh : bank j ≠ addr := by
      intro he
      have h := congrArg Fin.val he
      change j.val = 7 at h
      have := j.isLt
      omega
    simp only [a, Data.comap_regs, Data.set_regs, Function.update_of_ne hf, Function.update_of_ne hh]
  obtain ⟨y, hy, ⟨hyVals, hyFrame⟩, _⟩ := ExecWithin.rename_post (Fin.castLE_injective (by decide : 5 ≤ 9))
    (WordRangeFill.exec (first := unset e.stage ^ e.rows.card) (a.comap bank) ((hreg _ (by decide)).trans hc)
      ((hreg _ (by decide)).trans hl) (by simp [a, Data.comap, first])
      ((hreg _ (by decide)).trans hd) ((hreg _ (by decide)).trans h1) hmem
      (by simpa only [Nat.mul_zero, Nat.add_zero] using hfit))
  refine ⟨y, (he.seq hy).mono (by omega), ?_, hyFrame⟩
  intro c
  rw [cache_eq, product_unset]
  simpa only [Data.comap_mem, Nat.mul_zero, Nat.add_zero] using hyVals (rank c).val (rank c).isLt

theorem entryAt_firstRow {d u W : ℕ} (hu : 0 < u) (hm : d ≤ m) (hW : 0 < W)
    (i : Fin 61) (r c : Fin m) (hr : r.val < d) :
    (firstRow (entryAt i u r c hm hr hW)).val = rowBlockStart d W (substripWidth i u) r.val := by
  have h := rowBlock_contains_row hr hW (substripWidth_pos i hu)
  exact firstRow_interval (rowBlock_fit hm hr hW) (by omega) _ rfl

theorem entryAt_height {d u W : ℕ} (hm : d ≤ m) (hW : 0 < W) (i : Fin 61)
    (r c : Fin m) (hr : r.val < d) :
    (entryAt i u r c hm hr hW).rows.card = rowBlockHeight d W (substripWidth i u) r.val := by
  simp [entryAt]

namespace AddressRAM

abbrev stage : Fin 9 := 0
abbrev row : Fin 9 := 1
abbrev column : Fin 9 := 2
abbrev side : Fin 9 := 3
abbrev base : Fin 9 := 4
abbrev alphabet : Fin 9 := 5
abbrev rank : Fin 9 := 6
abbrev vector : Fin 9 := 7
abbrev slot : Fin 9 := 8

def code : Code .standard 9 := ram[
  vector ← stage * side;
  vector ← vector + row;
  vector ← vector * side;
  vector ← vector + column;
  vector ← vector * alphabet;
  vector ← base + vector;
  slot ← vector + rank ]

private theorem exec_addresses {w i r c m b q j : ℕ} (x : Data 9)
    (hi : x.regs stage = i) (hr : x.regs row = r)
    (hc : x.regs column = c) (hm : x.regs side = m)
    (hb : x.regs base = b) (hq : x.regs alphabet = q) (hj : x.regs rank = j)
    (hmpos : 0 < m) (hqpos : 0 < q) (hf : Fits w (b + (((i * m + r) * m + c) * q) + j)) :
    ∃ y, ExecWithin w code x y 7 ∧ y.mem = x.mem ∧
      y.regs vector = b + (((i * m + r) * m + c) * q) ∧
      y.regs slot = b + (((i * m + r) * m + c) * q) + j := by
  let a := i * m
  let rowIndex := a + r
  let stride := rowIndex * m
  let index := stride + c
  let offset := index * q
  let address := b + offset
  let out := address + j
  have hv : Fits w address := hf.of_le (Nat.le_add_right ..)
  have hs : Fits w offset := hv.of_le (Nat.le_add_left ..)
  have hindex : Fits w index := hs.of_le (Nat.le_mul_of_pos_right _ hqpos)
  have hstride : Fits w stride := hindex.of_le (Nat.le_add_right ..)
  have hrow : Fits w rowIndex := hstride.of_le (Nat.le_mul_of_pos_right _ hmpos)
  have haa : Fits w a := hrow.of_le (Nat.le_add_right ..)
  let y := (x.set vector a).set vector rowIndex |>.set vector stride |>.set vector index
    |>.set vector offset |>.set vector address |>.set slot out
  have he : ExecWithin w code x y 7 := by
    unfold code
    ram_eval [y, a, rowIndex, stride, index, offset, address, out,
      hi, hr, hc, hm, hb, hq, hj, haa, hrow, hstride, hindex, hs, hv, hf]
  refine ⟨y, he, rfl, ?_, ?_⟩
  · simp only [y, Data.set_regs, Function.update_of_ne (by decide : vector ≠ slot), Function.update_self]
    rfl
  · simp only [y, Data.set_regs, Function.update_self]
    rfl

theorem exec {w origin : ℕ} (e : Entry m) (ranking : EvenWires ≃ Fin letters)
    (c : EvenWires) (x : Data 9)
    (hi : x.regs stage = e.stage.val) (hr : x.regs row = (firstRow e).val)
    (hc : x.regs column = e.column.val) (hm : x.regs side = m)
    (hb : x.regs base = cacheStart origin m) (hq : x.regs alphabet = letters)
    (hj : x.regs rank = (ranking c).val) (hf : Fits w (selectorStart origin m)) :
    ∃ y, ExecWithin w code x y 7 ∧ y.mem = x.mem ∧
      y.regs vector = vectorBase origin e ∧ y.regs slot = (layout origin ranking).cache (e, c) := by
  have hv : Fits w (vectorBase origin e + (ranking c).val) := hf.of_le (by
    rw [← cache_eq origin e ranking c]
    exact Nat.add_le_add_left (cacheIndex_lt ranking e c).le _)
  have hqpos : 0 < letters := by decide
  obtain ⟨y, hy, hmem, hvector, hslot⟩ := exec_addresses x hi hr hc hm hb hq hj e.column.pos hqpos hv
  exact ⟨y, hy, hmem, hvector, hslot.trans (cache_eq origin e ranking c).symm⟩

end AddressRAM

end Rubik.Cube.Slotnet61.IntegerScores.DepthPass.CacheInit
