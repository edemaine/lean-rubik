module

public import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Copy a list of addressed words into a contiguous buffer. -/

@[expose] public section

namespace Rubik.IndexedCopyRAM

open Cslib.WordRAM

abbrev cursor : Fin 8 := 0
abbrev limit : Fin 8 := 1
abbrev source : Fin 8 := 2
abbrev dest : Fin 8 := 3
abbrev one : Fin 8 := 4
abbrev readSlot : Fin 8 := 5
abbrev value : Fin 8 := 6
abbrev writeSlot : Fin 8 := 7

def step : Code .standard 8 := ram[
  readSlot ← source + cursor;
  readSlot ← *readSlot;
  value ← *readSlot;
  writeSlot ← dest + cursor;
  *writeSlot ← value;
  cursor ← cursor + one]

def code : Code .standard 8 := .loop (.lt cursor limit) step

structure Registers (x : Data 8) (ptr out n : ℕ) : Prop where
  count : x.regs limit = n
  positions : x.regs source = ptr
  output : x.regs dest = out
  increment : x.regs one = 1

theorem exec {w ptr out : ℕ} (addresses : List ℕ) (x : Data 8)
    (hr : Registers x ptr out addresses.length) (hc : x.regs cursor = 0)
    (hdesc : Block.HoldsList ptr addresses x.mem) (hptr : ptr + addresses.length ≤ out)
    (hbefore : ∀ a ∈ addresses, a < out) (hval : ∀ a ∈ addresses, Fits w (x.mem a))
    (hspace : Fits w (out + addresses.length)) :
    ∃ y, ExecWithin w code x y (8 * addresses.length + 2) ∧
      Block.HoldsList out (addresses.map x.mem) y.mem ∧
      ∀ a, a < out ∨ out + addresses.length ≤ a → y.mem a = x.mem a := by
  let n := addresses.length
  let P (j : ℕ) (y : Data 8) : Prop :=
    Registers y ptr out n ∧
    (∀ k : Fin n, k.val < j → y.mem (out + k.val) = x.mem (addresses.get k)) ∧
    ∀ a, a < out ∨ out + j ≤ a → y.mem a = x.mem a
  have hStep (y : Data 8) (hy : P (y.regs cursor) y) (hj : y.regs cursor < n) :
      ∃ z, ExecWithin w step y z 6 ∧ P (y.regs cursor + 1) z ∧ z.regs cursor = y.regs cursor + 1 := by
    let j := y.regs cursor
    let ix : Fin n := ⟨j, hj⟩
    let addr := addresses.get ix
    let datum := x.mem addr
    let a := (y.set readSlot (ptr + j)).set readSlot addr
    let b := (a.set value datum).set writeSlot (out + j)
    let c := (b.write (out + j) datum).set cursor (j + 1)
    have hSource : y.mem (ptr + j) = addr :=
      (hy.2.2 _ (.inl ((Nat.add_lt_add_left hj _).trans_le hptr))).trans (hdesc ix)
    have hFrom : y.mem addr = datum := hy.2.2 _ (.inl (hbefore _ (List.get_mem ..)))
    have hAddr := hspace.of_le (show ptr + j ≤ out + n by omega)
    have hDest := hspace.of_le (Nat.add_le_add_left hj.le out)
    have hIndex := hspace.of_le (show j + 1 ≤ out + n by omega)
    have hFitFrom := hspace.of_le ((hbefore addr (List.get_mem ..)).le.trans (Nat.le_add_right ..))
    have hFitDatum := hval addr (List.get_mem ..)
    have hrun : ExecWithin w step y c 6 := by
      obtain ⟨hLimit, hSrc, hOut, hOne⟩ := hy.1
      unfold step
      ram_eval [a, b, c, j, datum, addr, hSrc, hOut, hOne, hSource, hFrom,
        hAddr, hDest, hIndex, hFitFrom, hFitDatum]
    refine ⟨c, hrun, ⟨?_, ?_, ?_⟩, ?_⟩
    · have hh := hy.1
      cases hh
      constructor <;> assumption
    · intro k hk
      by_cases he : k.val = j
      · have he' : k = ix := Fin.ext he
        subst k
        simp [a, b, c, datum, addr, ix, Data.write, Data.set, j]
      · have hne : out + k.val ≠ out + j := by omega
        change Function.update y.mem (out + j) datum (out + k.val) = _
        rw [Function.update_of_ne hne]
        exact hy.2.1 k (by omega)
    · intro addr ha
      have hne : addr ≠ out + j := by rcases ha with ha | ha <;> omega
      have hp : addr < out ∨ out + j ≤ addr := by rcases ha with ha | ha <;> omega
      simpa [a, b, c, Data.write, Data.set, hne] using hy.2.2 addr hp
    · change (Function.update b.regs cursor (j + 1)) cursor = j + 1
      exact Function.update_self _ _ _
  have hStart : P (x.regs cursor) x := ⟨hr, by simp only [hc, Nat.not_lt_zero]; simp, fun _ _ => rfl⟩
  obtain ⟨y, hy, hEnd, _⟩ := ExecWithin.loop_count P (fun _ hz => hz.1.count) hStep (by omega) hStart
  refine ⟨y, ?_, ?_, hEnd.2.2⟩
  · simpa only [code, n, hc, Nat.sub_zero, Nat.mul_comm] using hy
  · intro k
    let i : Fin n := ⟨k.val, by simpa only [List.length_map] using k.isLt⟩
    change y.mem (out + k.val) = (addresses.map x.mem)[k.val]
    rw [List.getElem_map]
    exact hEnd.2.1 i i.isLt

end Rubik.IndexedCopyRAM
