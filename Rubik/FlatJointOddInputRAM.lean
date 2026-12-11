module

public import Rubik.FlatJointOddEmit
public import Rubik.FlatJointRAMTheorem
public import Rubik.FlatTernaryOddAdjustRAM
import all Rubik.FlatTernaryOddAdjustRAM
import all Rubik.FlatTernaryOddInput
import Mathlib.Tactic

/-! The odd solver uses the same interior routing, with a local adjustment
determined by the middle row, middle column, and strip parity. -/

@[expose] public section

namespace Rubik.Flat.JointRouting.SolverRAM

open Cslib.WordRAM RAMGeometryExpr
open Rubik.Flat.Odd (inner jointInput crossPrep crossRowFlag crossColFlag)
open Odd.AdjustRAM (pairWord wordKey)
open Conjugated (parity)
open Ternary.RowFlagsRAM (encodeOrbit decodeOrbit)

def oddEntry (k : ℕ) : ℕ :=
  encodeOrbit (col false (row true (col true (decodeOrbit (Odd.AdjustRAM.entry k)))))

theorem jointInput_orbit {m : ℕ} (q : Odd.State m) (w : ℕ) (i j : Fin m) :
    jointInput q w i j = col false (row true
      (let v := Odd.applyCols (Odd.applyRows (inner q i j) (crossRowFlag q i)) (crossColFlag q j)
       if parity (i.val / w) then row false v else v)) := by
  unfold jointInput Odd.jointShift
  simp [List.map_append, Odd.execute_append, Odd.execute_lift, execute_rowWord,
    execute_colWord, Odd.crossPrep_orbit]

theorem oddEntry_eq {m : ℕ} (q : Odd.State m) (w : ℕ) (i j : Fin m) :
    oddEntry (wordKey (encodeOrbit (inner q i j)) (pairWord (crossRowFlag q i))
      (pairWord (fun s => q none (some (j, s)))) (q none none).toNat
        (parity (i.val / w)).toNat) = encodeOrbit (jointInput q w i j) := by
  rw [jointInput_orbit, oddEntry]
  have hr : crossRowFlag q i = fun s => if s then crossRowFlag q i true else crossRowFlag q i false := by
    funext s; cases s <;> rfl
  have hc : (fun s => q none (some (j, s))) =
      fun s => if s then q none (some (j, true)) else q none (some (j, false)) := by
    funext s; cases s <;> rfl
  conv_lhs => rw [hr, hc, Odd.AdjustRAM.entry_decode]
  simp only [Ternary.RowFlagsRAM.decode_encode, Odd.adjustOrbit, col_col]
  rfl

abbrev oddRaw (t m : ℕ) := base t m 4
abbrev oddRows (t m : ℕ) := base t m 5
abbrev oddCols (t m : ℕ) := base t m 6
abbrev oddTable (t m : ℕ) := base t m 7
abbrev oddPivot (t m : ℕ) := oddTable t m + 1024

/-- Encoded odd-board input, with the middle row and column available
as individual bits and as two-bit orbit words. -/
structure OddColors {m : ℕ} (t : ℕ) (q : Odd.State m) (mem : ℕ → ℕ) : Prop where
  raw : ∀ i j : Fin m, mem (oddRaw t m + i.val * m + j.val) = encodeOrbit (inner q i j)
  rowBit : ∀ (i : Fin m) b, mem (oddRows t m + 2 * i.val + b.toNat) = (crossRowFlag q i b).toNat
  colBit : ∀ (j : Fin m) b, mem (oddCols t m + 2 * j.val + b.toNat) = (q none (some (j, b))).toNat
  rowPair : ∀ i : Fin m, mem (oddRows t m + 2 * m + i.val) = pairWord (crossRowFlag q i)
  colPair : ∀ j : Fin m, mem (oddCols t m + 2 * m + j.val) = pairWord (fun b => q none (some (j, b)))
  pivot : mem (oddPivot t m) = (q none none).toNat

def OddTable (t m : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ k < 1024, mem (oddTable t m + k) = oddEntry k

theorem OddColors.congr {t m : ℕ} {q : Odd.State m} {x y : ℕ → ℕ}
    (h : OddColors t q x) (e : ∀ a, oddRaw t m ≤ a → a < out t m → y a = x a) :
    OddColors t q y := by
  change ∀ a, base t m 4 ≤ a → a < out t m → y a = x a at e
  have bound₄ : base t m 4 + m * m ≤ base t m 5 := span_poly (by nlinarith)
  have bound₅ : base t m 5 + 3 * m ≤ base t m 6 := span_poly (by nlinarith)
  have bound₆ : base t m 6 + 3 * m ≤ base t m 7 := span_poly (by nlinarith)
  have bound₇ : base t m 7 + 1024 ≤ base t m 8 := span_poly (by nlinarith)
  have bound₈ : base t m 8 < out t m := by
    change base t m 8 < base t m (8 + 1)
    rw [← base_add t m 8]
    have := pitch_large t m
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hi := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    have hj := j.isLt
    rw [e _ (Nat.le_add_right .. |>.trans (Nat.le_add_right ..)) ((show base t m 4 + i.val * m + j.val < base t m 5 by omega).trans_le
      (base_mono t m (by decide))), h.raw]
  · intro i b
    have h₁ := i.isLt
    have h₂ := Bool.toNat_le b
    rw [e _ ((base_mono t m (by decide : 4 ≤ 5)).trans (Nat.le_add_right .. |>.trans (Nat.le_add_right ..)))
      ((show base t m 5 + 2 * i.val + b.toNat < base t m 6 by omega).trans_le (base_mono t m (by decide))), h.rowBit]
  · intro j b
    have h₁ := j.isLt
    have h₂ := Bool.toNat_le b
    rw [e _ ((base_mono t m (by decide : 4 ≤ 6)).trans (Nat.le_add_right .. |>.trans (Nat.le_add_right ..)))
      ((show base t m 6 + 2 * j.val + b.toNat < base t m 7 by omega).trans_le (base_mono t m (by decide))), h.colBit]
  · intro i
    have hi := i.isLt
    rw [e _ ((base_mono t m (by decide : 4 ≤ 5)).trans (Nat.le_add_right .. |>.trans (Nat.le_add_right ..)))
      ((show base t m 5 + 2 * m + i.val < base t m 6 by omega).trans_le (base_mono t m (by decide))), h.rowPair]
  · intro j
    have hj := j.isLt
    rw [e _ ((base_mono t m (by decide : 4 ≤ 6)).trans (Nat.le_add_right .. |>.trans (Nat.le_add_right ..)))
      ((show base t m 6 + 2 * m + j.val < base t m 7 by omega).trans_le (base_mono t m (by decide))), h.colPair]
  · rw [e _ ((base_mono t m (by decide : 4 ≤ 7)).trans (Nat.le_add_right ..))
      (bound₇.trans_lt bound₈), h.pivot]

theorem joint_afterFlag (w i : ℕ) : Emit.afterFlag w 7 i false = parity (i / w) := by
  unfold Emit.afterFlag
  cases parity (i / w) <;> rfl


def adjustLayout (t m : ℕ) : Odd.AdjustRAM.Layout :=
  ⟨oddRaw t m, oddRows t m + 2 * m, oddCols t m + 2 * m, flags t m, oddTable t m, raw t m⟩

def adjustArgs (b : Bool) (i : Fin 22) : E :=
  ([0, dim * dim, dim, exprBase 4, exprBase 5 + 2 * dim, exprBase 6 + 2 * dim,
    exprBase 2, .constant b.toNat, exprBase 7, exprBase 0, 1, 2, 4, 16] : List E)[i.val]?.getD 0

theorem adjust_good (b : Bool) (i : Fin 22) : Good (adjustArgs b i) := by cases b <;> fin_cases i <;> decide

def adjustCode (b : Bool) : Code .standard R :=
  call (by decide) none (adjustArgs b) (Good.sized (adjust_good b)) Odd.AdjustRAM.code

private theorem adjustSpace (t m : ℕ) : Odd.AdjustRAM.SpaceWith (wordWidth t m) m (adjustLayout t m) := by
  have hs₀ : raw t m + m * m ≤ planes t m := span_poly (by nlinarith)
  have hs₄ : oddRaw t m + m * m ≤ base t m 5 := span_poly (by nlinarith)
  have hs₅ : oddRows t m + 3 * m ≤ base t m 6 := span_poly (by nlinarith)
  have hs₆ : oddCols t m + 3 * m ≤ base t m 7 := span_poly (by nlinarith)
  have hs₇ : oddTable t m + 1024 ≤ base t m 8 := span_poly (by nlinarith)
  have hbelow (s : ℕ) (hs : 1 ≤ s) := hs₀.trans (base_mono t m hs)
  have fit (s v : ℕ) (hs : s ≤ 10) (hv : v ≤ base t m s) : Fits (wordWidth t m) v :=
    fits_addr (hv.trans (base_mono t m hs))
  refine ⟨.inr (hbelow 4 (by decide)), fit 5 _ (by decide) hs₄,
    .inr ((hbelow 5 (by decide)).trans (Nat.le_add_right ..)), fit 6 _ (by decide) ?_,
    .inr ((hbelow 6 (by decide)).trans (Nat.le_add_right ..)), fit 7 _ (by decide) ?_,
    .inr (hbelow 2 (by decide)), fit 3 _ (by decide) (flags_end t m),
    .inr (hbelow 7 (by decide)), fit 8 _ (by decide) hs₇, fit 1 _ (by decide) hs₀⟩
  · change oddRows t m + 2 * m + m ≤ _
    omega
  · change oddCols t m + 2 * m + m ≤ _
    omega

theorem adjust_exec {t m : ℕ} (ht : 0 < t) (hm : 0 < m) (q : Odd.State m)
    (x : Data R) (hr : Reads t m x) (hc : OddColors t q x.mem) (hT : OddTable t m x.mem)
    (hf : ∀ i < m, x.mem (flags t m + i) = (parity (i / wFor t m)).toNat) :
    ∃ y, ExecWithin (wordWidth t m) (adjustCode (q none none)) x y (1500 * (m + 1) ^ 2) ∧
      Reads t m y ∧ y.regs dest = x.regs dest ∧
      (∀ i j : Fin m, y.mem (raw t m + i.val * m + j.val) = encodeOrbit (jointInput q (wFor t m) i j)) ∧
      ∀ a, a < raw t m ∨ raw t m + m * m ≤ a → y.mem a = x.mem a := by
  let cen := q none none
  let l := adjustLayout t m
  obtain ⟨y, hy, hyr, ⟨hyVal, hyFrame⟩, hyDest⟩ := call_exec (n := 22) (time := 25 * m ^ 2 + 2)
    (by decide) none (adjustArgs cen) (Good.sized (adjust_good cen)) Odd.AdjustRAM.code x hr
    (fun i => good_safe ht (adjust_good cen i))
    (P := fun a =>
      (∀ i j : Fin m, a.mem (raw t m + i.val * m + j.val) = encodeOrbit (jointInput q (wFor t m) i j)) ∧
      ∀ a', a' < raw t m ∨ raw t m + m * m ≤ a' → a.mem a' = x.mem a') (by
    intro a ham hargs _
    have vals (i : Fin 22) := hargs i (Option.some_ne_none _)
    have ha : Odd.AdjustRAM.Registers l m cen.toNat a := by
      have hdim : params t m 0 = m := rfl
      constructor
      all_goals first | exact vals _ | (rw [vals]; simp [adjustArgs, l, adjustLayout, Expr.eval, evalBase, hdim])
    have hv : Odd.AdjustRAM.ValuesWith oddEntry l m cen.toNat a.mem :=
      ⟨by
        intro k hk
        let i : Fin m := ⟨k / m, (Nat.div_lt_iff_lt_mul hm).mpr hk⟩
        let j : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
        have he : i.val * m + j.val = k := by simpa [i, j, Nat.mul_comm] using Nat.div_add_mod k m
        change a.mem (oddRaw t m + k) < 16
        rw [ham, ← he, ← Nat.add_assoc, hc.raw]
        exact Ternary.RowFlagsRAM.encodeOrbit_lt _,
        fun i hi => by rw [ham]; exact (hc.rowPair ⟨i, hi⟩).trans_lt (Odd.AdjustRAM.pairWord_lt _),
        fun j hj => by rw [ham]; exact (hc.colPair ⟨j, hj⟩).trans_lt (Odd.AdjustRAM.pairWord_lt _),
        fun i hi => by rw [ham]; exact (hf i hi).trans_lt (by have := Bool.toNat_le (parity (i / wFor t m)); omega),
        by have := Bool.toNat_le cen; omega, fun k hk => by rw [ham]; exact hT k hk⟩
    obtain ⟨z, hz, hzv, hzf⟩ := Odd.AdjustRAM.execWith l a ha hm (vals 0) (adjustSpace t m) hv
    refine ⟨z, hz, ?_, fun a' h => (hzf a' h).trans (congrFun ham a')⟩
    intro i j
    let k := i.val * m + j.val
    have hk : k < m * m := by
      have he := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at he
      have := j.isLt
      unfold k
      omega
    have hki : k / m = i.val := by
      unfold k
      rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hkj : k % m = j.val := by
      unfold k
      rw [Nat.mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [Nat.add_assoc]
    change z.mem (l.output + k) = _
    rw [hzv k hk, Odd.AdjustRAM.addressKey, hki, hkj, ham]
    change oddEntry (wordKey (x.mem (oddRaw t m + k)) (x.mem (oddRows t m + 2 * m + i.val))
      (x.mem (oddCols t m + 2 * m + j.val)) cen.toNat (x.mem (flags t m + i.val))) = _
    unfold k
    rw [← Nat.add_assoc, hc.raw, hc.rowPair, hc.colPair, hf _ i.isLt]
    exact oddEntry_eq q (wFor t m) i j)
  have hcost := setupTime_le (by decide) none (adjustArgs cen) (Good.sized (adjust_good cen))
  exact ⟨y, hy.mono (by nlinarith), hyr, hyDest rfl, hyVal, hyFrame⟩

end Rubik.Flat.JointRouting.SolverRAM
