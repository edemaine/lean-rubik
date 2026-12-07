module

public import Rubik.RAMGeometryRecords
public import Rubik.FlatTernaryStageSound
import Mathlib.Tactic

/-! Generate all strip-emission descriptors from the dimensions and the
plane and scratch addresses. -/

@[expose] public section

namespace Rubik.Flat.Ternary.StageGeometryRAM

open Cslib.WordRAM RAMGeometryExpr

abbrev E := Expr 9
abbrev idx : Fin 9 := 0
abbrev stop : Fin 9 := 1
abbrev one : Fin 9 := 2

def args (m w planes scratch : ℕ) (stage : Fin 3) : Fin 9 → ℕ :=
  ![0, Sparse.oddStripCount m w, 1, m, w, planes, scratch, stage.val, m.log2 + 1]

def stripStart : E := Expr.var 0 * Expr.var 4
def rows : E := 2 * minimum (Expr.var 4) (Expr.var 3 - stripStart)
def first : E := 2 * minimum (Expr.var 3) stripStart
def sentinel : E := .bin .shiftLeft 1 rows

def expressions : List E :=
  let m := Expr.var 3
  let plane := Expr.var 5 + Expr.var 7 * (2 * m * m)
  let src := plane + first * m
  let scratch := Expr.var 6
  [0, src, scratch, rows, m, 0, 1, m, scratch, scratch + m, rows + Expr.var 8,
    rows, first, m, m, sentinel, 0]

theorem eval_fields (m w planes scratch t : ℕ) (stage : Fin 3) :
    recordAt expressions idx (args m w planes scratch stage) t =
      ((StageRAM.fields (StageRAM.layout m w t planes scratch stage)).map Prod.snd) := by
  simp [recordAt, recordWords, expressions, rows, first, sentinel, stripStart, idx, args,
    Expr.eval, StageRAM.fields, StageRAM.layout, StageRAM.firstRow, StageRAM.height,
    PlanesRAM.planeBase, Nat.shiftLeft_eq, Nat.mul_comm (min w (m - t * w)) 2]

private theorem expr_bound (e : E) (he : e ∈ expressions) :
    (e.Arithmetic ∨ e = sentinel) ∧ e.size ≤ 64 ∧ e.literalMax ≤ 2 := by
  have h : expressions.all (fun e => decide ((e.Arithmetic ∨ e = sentinel) ∧
      e.size ≤ 64 ∧ e.literalMax ≤ 2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

abbrev dest : Fin 74 := 73

def code : Code .standard 74 :=
  streamCode (Fin.castLE (by decide) idx) (Fin.castLE (by decide) stop) dest (Fin.castLE (by decide) one)
    expressions (fun e he => by have := (expr_bound e he).2.1; omega)

theorem exec {m w W out bound planes scratch : ℕ} (stage : Fin 3) (x : Data 74)
    (hw : 0 < w) (hb : ∀ i, args m w planes scratch stage i ≤ bound) (h₂ : 2 ≤ bound)
    (hfit : Fits W ((bound + 2) ^ 64)) (hpower : Fits W (2 ^ (2 * w)))
    (hspace : Fits W (out + Sparse.oddStripCount m w * 17))
    (hi : x.regs (Fin.castLE (by decide) idx) = 0)
    (hread : ∀ i : Fin 9, i ≠ idx → x.regs (Fin.castLE (by decide) i) = args m w planes scratch stage i)
    (hd : x.regs dest = out) :
    ∃ y, ExecWithin W code x y ((recordCost expressions + 3) * (m + 2) + 2) ∧
      (∀ i < Sparse.oddStripCount m w, Block.HoldsList (out + i * 17)
        ((StageRAM.fields (StageRAM.layout m w i planes scratch stage)).map Prod.snd) y.mem) ∧
      ∀ a, a < out ∨ out + Sparse.oddStripCount m w * 17 ≤ a → y.mem a = x.mem a := by
  let n := Sparse.oddStripCount m w
  let input := args m w planes scratch stage
  have hn : n ≤ bound := hb stop
  have hf : Fits W n := hfit.of_le
    (hn.trans ((show bound ≤ bound + 2 by omega).trans (Nat.le_self_pow (by decide) _)))
  have hs (j : ℕ) (hj : j < n) (e : E) (he : e ∈ expressions) :
      e.Safe W (Function.update input idx j) := by
    obtain ⟨hAr, hsz, hmax⟩ := expr_bound e he
    let v := Function.update input idx j
    have hv (i : Fin 9) : v i ≤ bound := by
      by_cases he : i = idx
      · subst i; simp only [v, Function.update_self]; omega
      · rw [show v i = input i from Function.update_of_ne he _ _]; exact hb i
    rcases hAr with ha | rfl
    · exact Expr.safe_of_bound ha _ bound hv (hmax.trans h₂)
        (hfit.of_le (Nat.pow_le_pow_right (by omega) hsz))
    · have hrow : rows.eval v = 2 * min w (m - j * w) := by
        simp [rows, stripStart, v, input, idx, args, Expr.eval]
      have hAr : rows.Arithmetic := by decide
      have hconst : rows.literalMax ≤ bound := (show rows.literalMax ≤ 2 by decide).trans h₂
      have hsz : rows.size ≤ 64 := by decide
      change Fits W 1 ∧ rows.Safe W v ∧ Fits W (1 <<< rows.eval v)
      refine ⟨hpower.of_le (Nat.one_le_pow _ _ (by decide)),
        Expr.safe_of_bound hAr _ bound hv hconst (hfit.of_le (Nat.pow_le_pow_right (by omega) hsz)), ?_⟩
      rw [Nat.shiftLeft_eq, Nat.one_mul, hrow]
      exact hpower.of_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (min_le_left ..)))
  have hlen : expressions.length = 17 := rfl
  obtain ⟨y, hy, hyWord, hyMem, _⟩ := stream_exec (n := n) idx stop one dest expressions x (by decide)
    input (by decide) (by decide) (by decide) (fun e he => by have := (expr_bound e he).2.1; change 9 + e.size ≤ 73; omega)
    hi hread rfl rfl hd (by change Fits W (out + n * expressions.length); rwa [hlen]) hf hs
  have hcount : n ≤ m + 2 := (Sparse.oddStripCount_bounds m w).2.trans
    (Nat.add_le_add_right (Nat.div_le_self m w) _)
  refine ⟨y, hy.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcount) _), ?_, ?_⟩
  · intro i hi
    have hlen' (j : ℕ) : (recordAt expressions idx input j).length = 17 := by simp [recordAt, recordWords, hlen]
    let k : Fin (List.range n).length := ⟨i, by rwa [List.length_range]⟩
    have hh := (RAMDescriptorWriter.holds_records_iff _ hlen').mp hyWord k
    have hk : (List.range n).get k = i := by simp [k]
    rw [hk] at hh
    rw [← eval_fields]
    exact hh
  · simpa only [hlen] using hyMem

end Rubik.Flat.Ternary.StageGeometryRAM
