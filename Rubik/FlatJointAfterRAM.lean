module

public import Rubik.FlatJointEmit
public import Rubik.RAMGeometryRecords
public import Rubik.FlatTernaryMoveScanRAM
import all Rubik.FlatTernaryGroupedMoves
import all Rubik.RAMDescriptorWriter
import Mathlib.Tactic

/-! Generate the row selectors from the fixed pass schedule. The same
move scanner used by the other flat solvers emits the selected rows. -/

@[expose] public section

namespace Rubik.Flat.JointRouting.AfterRAM

open Cslib.WordRAM RAMGeometryExpr Emit
open Rubik.Flat.Ternary
open Rubik.Flat.Ternary.GroupedRAM (encodeMove rowTag)
open Conjugated (parity)

abbrev E := Expr 4
abbrev idx : Fin 4 := 0
abbrev stop : Fin 4 := 1
abbrev one : Fin 4 := 2
abbrev dest : Fin 37 := 36

def args (m w : ℕ) : Fin 4 → ℕ := ![0, m, 1, w]

def mask (k : ℕ) (b : Bool) : ℕ :=
  ((stepAt false k).after.val.testBit b.toNat).toNat +
    2 * ((stepAt true k).after.val.testBit b.toNat).toNat

theorem mask_le (k : ℕ) (b : Bool) : mask k b ≤ 3 := by
  have h₀ := Bool.toNat_le ((stepAt false k).after.val.testBit b.toNat)
  have h₁ := Bool.toNat_le ((stepAt true k).after.val.testBit b.toNat)
  unfold mask
  omega

def expr (k : ℕ) (b : Bool) : E :=
  .bin .mod (.bin .div (.constant (mask k b))
    (.bin .add (.constant 1) (.bin .mod (.bin .div (.var idx) (.var 3)) (.constant 2))))
    (.constant 2)

private theorem eval_expr (m w k i : ℕ) (b : Bool) :
    (expr k b).eval (Function.update (args m w) idx i) = (afterFlag w k i b).toNat := by
  have hne : (3 : Fin 4) ≠ idx := by decide
  simp only [expr, Expr.eval, afterFlag]
  have he : (args m w) 3 = w := rfl
  change mask k b / (1 + i / (args m w 3) % 2) % 2 = _
  rw [he]
  rcases Nat.mod_two_eq_zero_or_one (i / w) with h | h <;>
    cases ha : (stepAt false k).after.val.testBit b.toNat <;>
    cases hb : (stepAt true k).after.val.testBit b.toNat <;>
    simp [mask, parity, h, ha, hb]

def code (k : ℕ) (b : Bool) : Code .standard 37 :=
  streamCode (Fin.castLE (by decide) idx) (Fin.castLE (by decide) stop) dest
    (Fin.castLE (by decide) one) [expr k b] (by
      intro e he
      obtain rfl := List.mem_singleton.mp he
      simp [expr, Expr.size])

theorem exec {W m w base bound : ℕ} (k : ℕ) (b : Bool) (x : Data 37)
    (hb : ∀ i : Fin 4, args m w i ≤ bound) (h₃ : 3 ≤ bound)
    (hf : Fits W ((bound + 2) ^ 32)) (hs : Fits W (base + m))
    (hi : x.regs (Fin.castLE (by decide) idx) = 0)
    (hread : ∀ i : Fin 4, i ≠ idx → x.regs (Fin.castLE (by decide) i) = args m w i)
    (hd : x.regs dest = base) :
    ∃ y, ExecWithin W (code k b) x y ((recordCost [expr k b] + 3) * m + 2) ∧
      (∀ i < m, y.mem (base + i) = (afterFlag w k i b).toNat) ∧
      ∀ a, a < base ∨ base + m ≤ a → y.mem a = x.mem a := by
  have hfit (i : ℕ) (hi : i < m) (e : E) (he : e ∈ [expr k b]) :
      e.Safe W (Function.update (args m w) idx i) := by
    obtain rfl := List.mem_singleton.mp he
    apply Expr.safe_of_bound (by simp [expr, Expr.Arithmetic]) _ bound
    · intro j
      by_cases hj : j = idx
      · subst j
        rw [Function.update_self]
        exact hi.le.trans (hb stop)
      · simpa only [Function.update_of_ne hj] using hb j
    · exact (show (expr k b).literalMax ≤ 3 by
        change max (max (mask k b) (max 1 (max (max 0 0) 2))) 2 ≤ 3
        simp [mask_le k b]).trans h₃
    · exact hf.of_le (Nat.pow_le_pow_right (by omega) (by simp [expr, Expr.size]))
  have hn : Fits W m := hf.of_le ((show m ≤ bound from hb stop).trans
    ((show bound ≤ bound + 2 by omega).trans (Nat.le_self_pow (by decide) _)))
  obtain ⟨y, hy, hwords, hframe, _⟩ := stream_exec (n := m) idx stop one dest [expr k b] x
    (by decide) (args m w) (by decide) (by decide) (by decide) (by
      intro e he
      obtain rfl := List.mem_singleton.mp he
      simp [expr, Expr.size, dest]) hi hread rfl rfl hd (by simpa using hs) hn hfit
  refine ⟨y, hy, ?_, ?_⟩
  · intro j hj
    have hlen (i : ℕ) : (recordAt [expr k b] idx (args m w) i).length = 1 := by
      simp [recordAt, recordWords]
    let ix : Fin (List.range m).length := ⟨j, by simpa using hj⟩
    have hh := (RAMDescriptorWriter.holds_records_iff _ hlen).mp hwords ix
    have hix : (List.range m).get ix = j := by simp [ix]
    rw [hix] at hh
    have hh' := hh (⟨0, by simp [hlen]⟩ : Fin (recordAt [expr k b] idx (args m w) j).length)
    simpa [recordAt, recordWords, ix, eval_expr, Block.read] using hh'
  · simpa using hframe

def scan (m base : ℕ) (b : Bool) : MoveScanRAM.Layout :=
  ⟨m, base, 1, 1, 18 * (b.toNat + 1) + rowTag, 36⟩

theorem scan_words {m w k base : ℕ} (b : Bool) (mem : ℕ → ℕ)
    (h : ∀ i < m, mem (base + i) = (afterFlag w k i b).toNat) :
    MoveScanRAM.moves (scan m base b) mem = (afterWord m w k b).map encodeMove := by
  unfold MoveScanRAM.moves afterWord afterRows
  change (List.range m).flatMap (MoveScanRAM.record (scan m base b) mem) = _
  rw [← Rubik.Flat.Ternary.GroupedRAM.finRange_values, List.flatMap_map]
  have he (i : Fin m) :
      MoveScanRAM.record (scan m base b) mem i.val =
        if afterFlag w k i.val b then [encodeMove (.row i b)] else [] := by
    unfold MoveScanRAM.record MoveScanRAM.sourceAt MoveScanRAM.moveAt
    simp only [scan, Nat.mul_one, h _ i.isLt, encodeMove]
    have ha : 18 * (b.toNat + 1) + rowTag + i.val * 36 = 18 * (2 * i.val + b.toNat + 1) + rowTag := by ring
    rw [ha]
    cases afterFlag w k i.val b <;> rfl
  simp_rw [he]
  induction List.finRange m with
  | nil => rfl
  | cons i xs ih =>
    cases hb : afterFlag w k i.val b <;> simp [hb, ih]

end Rubik.Flat.JointRouting.AfterRAM
