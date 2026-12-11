module

public import Rubik.FlatFourChoiceOddInput
public import Rubik.FlatFourChoiceRowFlagsRAM
public import Rubik.FlatTernaryOddAdjustRAM
import all Rubik.FlatTernaryOddAdjustRAM
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Read the odd cross words and perform the local interior adjustment
using a fixed 1024-entry table. -/

@[expose] public section

namespace Rubik.Flat.Odd.FourChoiceRAM.AdjustRAM

open Cslib.WordRAM FourChoice

export Rubik.Flat.Odd.AdjustRAM
  (pairWord wordKey entry index cells columns colors rowFlags colFlags parities pivot table dest
    one two four sixteen code Layout Registers Space Values addressKey exec)

theorem entry_adjust {m : ℕ} (q : State m) (u : ℕ) (i j : Fin m) :
    entry (wordKey (RowFlagsRAM.encodeOrbit (inner q i j)) (pairWord (crossRowFlag q i))
      (pairWord (fun s => q none (some (j, s)))) (q none none).toNat
        (Conjugated.parity (i.val / wide u)).toNat) =
      RowFlagsRAM.encodeOrbit (fourChoiceInput q u i j) := by
  rw [fourChoiceInput_orbit]
  have hr : crossRowFlag q i = fun s => if s then crossRowFlag q i true else crossRowFlag q i false := by
    funext s; cases s <;> rfl
  have hc : (fun s => q none (some (j, s))) =
      fun s => if s then q none (some (j, true)) else q none (some (j, false)) := by
    funext s; cases s <;> rfl
  conv_lhs => rw [hr, hc, Rubik.Flat.Odd.AdjustRAM.entry_decode]
  congr 2 <;> funext s <;> cases s <;> rfl

structure Input {m : ℕ} (W u : ℕ) (l : Layout) (q : State m) (x : Data 22) : Prop where
  registers : Registers l m (q none none).toNat x
  zero : x.regs index = 0
  space : Space W m l
  raw : ∀ i j : Fin m, x.mem (l.raw + i.val * m + j.val) =
    RowFlagsRAM.encodeOrbit (inner q i j)
  rows : ∀ i : Fin m, x.mem (l.rows + i.val) = pairWord (crossRowFlag q i)
  columns : ∀ j : Fin m, x.mem (l.cols + j.val) = pairWord (fun s => q none (some (j, s)))
  parity : ∀ i : Fin m, x.mem (l.parity + i.val) = (Conjugated.parity (i.val / wide u)).toNat
  table : ∀ k < 1024, x.mem (l.table + k) = entry k

theorem exec_adjust {W m u : ℕ} (l : Layout) (q : State m) (x : Data 22)
    (h : Input W u l q x) (hm : 0 < m) :
    ∃ y, ExecWithin W code x y (25 * m ^ 2 + 2) ∧
      (∀ i j : Fin m, y.mem (l.output + i.val * m + j.val) =
        RowFlagsRAM.encodeOrbit (fourChoiceInput q u i j)) ∧
      ∀ a, a < l.output ∨ l.output + m * m ≤ a → y.mem a = x.mem a := by
  have hv : Values l m (q none none).toNat x.mem :=
    ⟨by
      intro k hk
      let i : Fin m := ⟨k / m, (Nat.div_lt_iff_lt_mul hm).mpr hk⟩
      let j : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
      have he : i.val * m + j.val = k := by
        have hs := Nat.div_add_mod k m
        rw [Nat.mul_comm m] at hs
        exact hs
      have hh := h.raw i j
      rw [Nat.add_assoc, he] at hh
      rw [hh]
      exact RowFlagsRAM.encodeOrbit_lt _,
      fun i hi => by rw [h.rows ⟨i, hi⟩]; exact Rubik.Flat.Odd.AdjustRAM.pairWord_lt _,
      fun j hj => by rw [h.columns ⟨j, hj⟩]; exact Rubik.Flat.Odd.AdjustRAM.pairWord_lt _,
      fun i hi => by rw [h.parity ⟨i, hi⟩]; cases Conjugated.parity (i / wide u) <;> decide,
      by cases q none none <;> decide, h.table⟩
  obtain ⟨y, hy, hyValue, hyMem⟩ := exec l x h.registers hm h.zero h.space hv
  refine ⟨y, hy, ?_, hyMem⟩
  intro i j
  let k := i.val * m + j.val
  have hk : k < m * m := by
    have hle := Nat.mul_le_mul_right m (show i.val + 1 ≤ m from i.isLt)
    rw [Nat.add_mul, Nat.one_mul] at hle
    have hj := j.isLt
    unfold k
    omega
  have hki : k / m = i.val := by
    unfold k
    rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hkj : k % m = j.val := by
    unfold k
    rw [Nat.mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [Nat.add_assoc, hyValue k hk, addressKey, hki, hkj]
  rw [show x.mem (l.raw + k) = _ from (Nat.add_assoc ..) ▸ h.raw i j, h.rows i, h.columns j, h.parity i]
  exact entry_adjust q u i j

end Rubik.Flat.Odd.FourChoiceRAM.AdjustRAM
