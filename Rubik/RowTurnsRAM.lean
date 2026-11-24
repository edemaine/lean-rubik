module

public import Rubik.ColumnTurnsRAM
public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Compact the active rows of one mask into an encoded slice-turn word. -/

@[expose] public section

namespace Rubik.Cube.RowTurnsRAM

open Cslib.WordRAM

def packedRow (base tag row : ℕ) : ℕ := 18 * (base + row + 1) + tag

def turns (base tag mask rows : ℕ) : List ℕ :=
  ((List.range rows).filter mask.testBit).map (packedRow base tag)

theorem turns_length_le (base tag mask rows : ℕ) :
    (turns base tag mask rows).length ≤ rows := by
  simpa [turns] using List.length_filter_le mask.testBit (List.range rows)

private theorem turns_succ (base tag mask rows : ℕ) :
    turns base tag mask (rows + 1) = turns base tag mask rows ++
      if mask.testBit rows then [packedRow base tag rows] else [] := by
  cases h : mask.testBit rows <;> simp [turns, List.range_succ, h]

abbrev row : Fin 11 := 0
abbrev limit : Fin 11 := 1
abbrev base : Fin 11 := 2
abbrev mask : Fin 11 := 3
abbrev output : Fin 11 := 4
abbrev written : Fin 11 := 5
abbrev tag : Fin 11 := 6
abbrev stride : Fin 11 := 7
abbrev one : Fin 11 := 8
abbrev digit : Fin 11 := 9
abbrev scratch : Fin 11 := 10

def testRow : Code .standard 11 := ram[
  digit ← mask >>> row;
  digit ← one &&& digit ]

def appendTurn : Code .standard 11 := ram[
  digit ← base + row;
  digit ← digit + one;
  digit ← digit * stride;
  digit ← digit + tag;
  scratch ← output + written;
  *scratch ← digit;
  written ← written + one ]

def appendIfActive : Code .standard 11 :=
  .branch (.eq digit one) appendTurn (.op (.copy scratch scratch))

def advance : Code .standard 11 := ram[row ← row + one]

def step : Code .standard 11 := .seq testRow (.seq appendIfActive advance)

def code : Code .standard 11 := .loop (.lt row limit) step

structure Registers (x : Data 11) (h b k dst t : ℕ) : Prop where
  height : x.regs limit = h
  start : x.regs base = b
  bits : x.regs mask = k
  dest : x.regs output = dst
  turn : x.regs tag = t
  scale : x.regs stride = 18
  unit : x.regs one = 1

private theorem digit_eq (k j : ℕ) : 1 &&& (k >>> j) = (k.testBit j).toNat := by
  have h := Nat.testBit_shiftRight k (i := j) (j := 0)
  simp only [Nat.add_zero] at h
  rw [Nat.one_and_eq_mod_two, ← h]
  cases he : (k >>> j) % 2 with
  | zero => simp [Nat.testBit_zero, he]
  | succ i =>
    have hi : i = 0 := by have := Nat.mod_lt (k >>> j) (by decide : 0 < 2); omega
    subst i
    simp [Nat.testBit_zero, he]

/-- Emit the turns for the set bits of a strip mask, in increasing row order.
The final count measures the compact output and determines its write footprint. -/
theorem exec {W h b k dst t : ℕ} (x : Data 11)
    (hr : Registers x h b k dst t) (hj : x.regs row = 0) (hn : x.regs written = 0)
    (haddr : Fits W (dst + h)) (hcode : Fits W (18 * (b + h + 1)))
    (hmask : Fits W k) (htag : t < 18) :
    ∃ y : Data 11, ExecWithin W code x y (13 * h + 2) ∧
      y.regs written = (turns b t k h).length ∧
      Block.HoldsList dst (turns b t k h) y.mem ∧
      ∀ a, a < dst ∨ dst + (turns b t k h).length ≤ a → y.mem a = x.mem a := by
  let I (j : ℕ) (y : Data 11) : Prop :=
    let moves := turns b t k j
    Registers y h b k dst t ∧ y.regs written = moves.length ∧ Block.HoldsList dst moves y.mem ∧
      ∀ a, a < dst ∨ dst + moves.length ≤ a → y.mem a = x.mem a
  have hbody (y : Data 11) (hy : I (y.regs row) y) (hlt : y.regs row < h) :
      ∃ z, ExecWithin W step y z 11 ∧ I (y.regs row + 1) z ∧
        z.regs row = y.regs row + 1 := by
    let j := y.regs row
    let moves := turns b t k j
    let count := moves.length
    obtain ⟨r, hcnt, hmem, hframe⟩ := hy
    have hbnd : count ≤ j := turns_length_le b t k j
    let shift := k >>> j
    let d := (k.testBit j).toNat
    let y' := (y.set digit shift).set digit d
    have hshift : Fits W shift := hmask.of_le (by
      dsimp [shift]
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_self _ _)
    have hd : Fits W d := hcode.of_le (by dsimp [d]; cases k.testBit j <;> simp; omega)
    have htest : ExecWithin W testRow y y' 2 := by
      unfold testRow
      ram_eval [y', shift, d, j, r.bits, r.unit, hshift, hd, digit_eq]
    have hjfit : Fits W (j + 1) := haddr.of_le (by omega)
    have hemit :
        ∃ u : Data 11, ExecWithin W appendIfActive y' u 8 ∧ u.regs row = j ∧ I (j + 1) u := by
      cases hdigit : k.testBit j
      · let u := y'.set scratch (y'.regs scratch)
        have hg : ¬(Cond.eq digit one).Holds y' := by simp +decide [y', d, hdigit, r.unit]
        have he : ExecWithin W appendIfActive y' u 3 :=
          ExecWithin.branch_neg hg ExecWithin.copy
        refine ⟨u, he.mono (by decide), by simp +decide [u, y', j], ?_⟩
        have hu : Registers u h b k dst t := by
          exact ⟨by simpa +decide [u, y'] using r.height, by simpa +decide [u, y'] using r.start,
            by simpa +decide [u, y'] using r.bits, by simpa +decide [u, y'] using r.dest,
            by simpa +decide [u, y'] using r.turn, by simpa +decide [u, y'] using r.scale,
            by simpa +decide [u, y'] using r.unit⟩
        change Registers u h b k dst t ∧ u.regs written = (turns b t k (j + 1)).length ∧ _
        simp only [turns_succ, hdigit, Bool.false_eq_true, ite_false, List.append_nil]
        exact ⟨hu, by simpa +decide [u, y', j] using hcnt, hmem, hframe⟩
      · let val := packedRow b t j
        let addr := dst + count
        let u := (y'.set digit (b + j)).set digit (b + j + 1)
          |>.set digit ((b + j + 1) * 18) |>.set digit val |>.set scratch addr
          |>.write addr val |>.set written (count + 1)
        have h₁ : Fits W (b + j) := hcode.of_le (by omega)
        have h₂ : Fits W (b + j + 1) := hcode.of_le (by omega)
        have h₃ : Fits W ((b + j + 1) * 18) := hcode.of_le (by omega)
        have h₄ : Fits W val := hcode.of_le (by unfold val packedRow; omega)
        have h₅ : Fits W addr := haddr.of_le (by dsimp [addr]; omega)
        have h₆ : Fits W (count + 1) := haddr.of_le (by omega)
        have hv : (b + j + 1) * 18 + t = val := by simp [val, packedRow, Nat.mul_comm]
        have he : ExecWithin W appendTurn y' u 7 := by
          unfold appendTurn
          ram_eval [u, y', j, val, addr, count, moves, r.start, r.unit, r.dest, r.turn, r.scale,
            hcnt, hv, h₁, h₂, h₃, h₄, h₅, h₆]
        have hg : (Cond.eq digit one).Holds y' := by simp +decide [y', d, hdigit, r.unit]
        refine ⟨u, ExecWithin.branch_pos hg he, by simp +decide [u, y', j], ?_⟩
        have hu : Registers u h b k dst t := by
          exact ⟨by simpa +decide [u, y'] using r.height, by simpa +decide [u, y'] using r.start,
            by simpa +decide [u, y'] using r.bits, by simpa +decide [u, y'] using r.dest,
            by simpa +decide [u, y'] using r.turn, by simpa +decide [u, y'] using r.scale,
            by simpa +decide [u, y'] using r.unit⟩
        change Registers u h b k dst t ∧ u.regs written = (turns b t k (j + 1)).length ∧
          Block.HoldsList dst (turns b t k (j + 1)) u.mem ∧ _
        rw [turns_succ, ite_eq_left hdigit]
        refine ⟨hu, by simp +decide [u, count, moves], ?_, ?_⟩
        · exact hmem.append_one val
        · intro a ha
          change Function.update y.mem addr val a = _
          have hne : a ≠ addr := by
            simp only [List.length_append, List.length_singleton] at ha
            dsimp [addr, count, moves]
            omega
          rw [Function.update_of_ne hne]
          apply hframe
          change a < dst ∨ dst + (moves ++ [val]).length ≤ a at ha
          simp only [List.length_append, List.length_singleton] at ha
          change a < dst ∨ dst + moves.length ≤ a
          omega
    obtain ⟨u, hu, hrow, hi⟩ := hemit
    let z := u.set row (j + 1)
    have hunit : u.regs one = 1 := hi.1.unit
    have hadv : ExecWithin W advance u z 1 := by
      unfold advance
      ram_eval [z, hrow, hunit, hjfit]
    have hI : I (j + 1) z := by
      obtain ⟨ru, hw, hs, hf⟩ := hi
      exact ⟨⟨by simpa +decide [z] using ru.height, by simpa +decide [z] using ru.start,
        by simpa +decide [z] using ru.bits, by simpa +decide [z] using ru.dest,
        by simpa +decide [z] using ru.turn, by simpa +decide [z] using ru.scale,
        by simpa +decide [z] using ru.unit⟩, by simpa +decide [z] using hw, hs, hf⟩
    exact ⟨z, htest.seq (hu.seq hadv), hI, by simp [z, j]⟩
  have hinit : I (x.regs row) x := by
    rw [hj]
    exact ⟨hr, hn, Block.holdsList_nil _ _, fun _ _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count I (fun _ hI => hI.1.height) hbody (by omega) hinit
  exact ⟨y, by simpa [code, hj, Nat.mul_comm] using he, hy.2⟩

end Rubik.Cube.RowTurnsRAM
