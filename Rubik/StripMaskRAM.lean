module

public import Rubik.StripRAM
public import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Gather a column's strip mask from stage masks stored by orbit. -/

@[expose] public section

namespace Rubik.StripMaskRAM

open Cslib.WordRAM

abbrev row : Fin 9 := 0
abbrev limit : Fin 9 := 1
abbrev base : Fin 9 := 2
abbrev stride : Fin 9 := 3
abbrev stage : Fin 9 := 4
abbrev one : Fin 9 := 5
abbrev packed : Fin 9 := 6
abbrev addr : Fin 9 := 7
abbrev bit : Fin 9 := 8

def step : Code .standard 9 := ram[
  addr ← row * stride;
  addr ← base + addr;
  bit ← *addr;
  bit ← bit >>> stage;
  bit ← bit &&& one;
  bit ← bit <<< row;
  packed ← packed ||| bit;
  row ← row + one ]

def code : Code .standard 9 := .loop (.lt row limit) step

/-- With a row-major array of orbit masks, a column is gathered in linear time
in the strip width. The selected stage supplies one bit per row. -/
theorem exec_with_frame {wordWidth rows start pitch t : ℕ} (x : Data 9)
    (hr : x.regs row = 0) (hl : x.regs limit = rows) (hb : x.regs base = start)
    (hs : x.regs stride = pitch) (ht : x.regs stage = t) (ho : x.regs one = 1)
    (hp : x.regs packed = 0)
    (haddr : Fits wordWidth (start + rows * pitch))
    (hwidth : Fits wordWidth (2 ^ rows))
    (hmem : ∀ i < rows, Fits wordWidth (x.mem (start + i * pitch))) :
    ∃ y : Data 9, ExecWithin wordWidth code x y (10 * rows + 2) ∧ y.mem = x.mem ∧
      y.regs packed = (Network.pack (fun i : Fin rows =>
        (x.mem (start + i.val * pitch)).testBit t)).toNat ∧
      y.regs limit = rows ∧ y.regs stride = pitch ∧ y.regs stage = t ∧ y.regs one = 1 := by
  let P (j : ℕ) (y : Data 9) : Prop :=
    y.regs limit = rows ∧ y.regs base = start ∧ y.regs stride = pitch ∧
    y.regs stage = t ∧ y.regs one = 1 ∧ y.mem = x.mem ∧ y.regs packed < 2 ^ j ∧
    ∀ i < j, (y.regs packed).testBit i = (x.mem (start + i * pitch)).testBit t
  have hbody (y : Data 9) (hy : P (y.regs row) y) (hj : y.regs row < rows) :
      ∃ z, ExecWithin wordWidth step y z 8 ∧ P (y.regs row + 1) z ∧
        z.regs row = y.regs row + 1 := by
    obtain ⟨hyl, hyb, hys, hyt, hyo, hym, hyp, hbits⟩ := hy
    let j := y.regs row
    let off := j * pitch
    let a := start + off
    let v := x.mem a
    let shifted := v >>> t
    let digit := shifted &&& 1
    let placed := digit <<< j
    let result := y.regs packed ||| placed
    have hj' : j + 1 ≤ rows := by omega
    have hle : a ≤ start + rows * pitch := Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _
    have hoff : Fits wordWidth off := haddr.of_le (by omega)
    have ha : Fits wordWidth a := haddr.of_le hle
    have hv : Fits wordWidth v := hmem j hj
    have hread : y.mem a = v := congrFun hym a
    have hshifted : Fits wordWidth shifted := hv.of_le (by
      dsimp [shifted]
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_self _ _)
    have hdigit : digit ≤ 1 := Nat.and_le_right
    have hd : Fits wordWidth digit := hshifted.of_le Nat.and_le_left
    have hplaced : placed < 2 ^ (j + 1) := by
      dsimp only [placed]
      rw [Nat.shiftLeft_eq, pow_succ]
      calc
        _ ≤ 1 * 2 ^ j := Nat.mul_le_mul_right _ hdigit
        _ < 2 ^ j * 2 := by simp
    have hresult : result < 2 ^ (j + 1) := Nat.or_lt_two_pow
      (hyp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j))) hplaced
    have hpow : 2 ^ (j + 1) ≤ 2 ^ rows := Nat.pow_le_pow_right (by decide) hj'
    have hfp : Fits wordWidth placed := hwidth.of_le (hplaced.le.trans hpow)
    have hfr : Fits wordWidth result := hwidth.of_le (hresult.le.trans hpow)
    have hn : Fits wordWidth (j + 1) := hwidth.of_le (hj'.trans (Nat.lt_two_pow_self).le)
    let z := (((((y.set addr off).set addr a).set bit v).set bit shifted).set bit digit)
      |>.set bit placed |>.set packed result |>.set row (j + 1)
    have he : ExecWithin wordWidth step y z 8 := by
      unfold step
      ram_eval [z, j, off, a, v, shifted, digit, placed, result,
        hyb, hys, hyt, hyo, hread, hoff, ha, hv, hshifted, hd, hfp, hfr, hn]
    have hzpack : z.regs packed = result := by simp +decide [z]
    refine ⟨z, he, ⟨?_, ?_, ?_, ?_, ?_, ?_, hzpack ▸ hresult, ?_⟩, ?_⟩
    · simpa +decide [z] using hyl
    · simpa +decide [z] using hyb
    · simpa +decide [z] using hys
    · simpa +decide [z] using hyt
    · simpa +decide [z] using hyo
    · exact hym
    · intro i hi
      rw [hzpack, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hij : i < j
      · simp [show ¬j ≤ i by omega, hbits i hij]
      · have hie : i = j := by omega
        subst i
        have hzero : (y.regs packed).testBit j = false := Nat.testBit_lt_two_pow hyp
        simp only [hzero, ge_iff_le, le_refl, decide_true, Nat.sub_self,
          Bool.true_and, Bool.false_or, digit, Nat.testBit_and, shifted, Nat.testBit_shiftRight,
          Nat.add_zero, show (1 : ℕ).testBit 0 = true by decide, Bool.and_true, v, a, off]
    · simp +decide [z, j]
  have hstart : P (x.regs row) x := ⟨hl, hb, hs, ht, ho, rfl, by simp [hr, hp], by simp [hr]⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1) hbody (by omega) hstart
  obtain ⟨hyl, _, hys, hyt, hyo, hyMem, hyVal, hyBits⟩ := hy
  refine ⟨y, by simpa [code, hr, Nat.mul_comm] using he, hyMem, Nat.eq_of_testBit_eq ?_,
    hyl, hys, hyt, hyo⟩
  intro i
  let mask := Network.pack (fun k : Fin rows => (x.mem (start + k.val * pitch)).testBit t)
  change (y.regs packed).testBit i = mask.toNat.testBit i
  by_cases hi : i < rows
  · have hbit : mask.getLsbD i = (x.mem (start + i * pitch)).testBit t :=
      Network.getLsbD_pack (fun k : Fin rows => (x.mem (start + k.val * pitch)).testBit t) ⟨i, hi⟩
    exact (hyBits i hi).trans hbit.symm
  · have hpw := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : rows ≤ i)
    rw [Nat.testBit_lt_two_pow (hyVal.trans_le hpw), Nat.testBit_lt_two_pow (mask.isLt.trans_le hpw)]

theorem exec {wordWidth rows start pitch t : ℕ} (x : Data 9)
    (hr : x.regs row = 0) (hl : x.regs limit = rows) (hb : x.regs base = start)
    (hs : x.regs stride = pitch) (ht : x.regs stage = t) (ho : x.regs one = 1)
    (hp : x.regs packed = 0)
    (haddr : Fits wordWidth (start + rows * pitch))
    (hwidth : Fits wordWidth (2 ^ rows))
    (hmem : ∀ i < rows, Fits wordWidth (x.mem (start + i * pitch))) :
    ∃ y : Data 9, ExecWithin wordWidth code x y (10 * rows + 2) ∧ y.mem = x.mem ∧
      y.regs packed = (Network.pack (fun i : Fin rows =>
        (x.mem (start + i.val * pitch)).testBit t)).toNat := by
  obtain ⟨y, he, hm, hp, _⟩ := exec_with_frame x hr hl hb hs ht ho hp haddr hwidth hmem
  exact ⟨y, he, hm, hp⟩

end Rubik.StripMaskRAM
