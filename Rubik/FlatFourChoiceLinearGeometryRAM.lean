module

public import Rubik.FlatFourChoiceRowGeometryRAM
public import Rubik.FlatFourChoiceTagPassRAM
public import Rubik.FlatTernaryPlanesRAM
import Mathlib.Tactic

/-! Generate the remaining dimension-dependent records for preparation,
tagging, plane expansion, and the conditional-score tables. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.LinearGeometryRAM

open Cslib.WordRAM RAMGeometryExpr

inductive Kind where
  | strips
  | rows
  | tags
  | planes
  | parity
  | tails
  deriving DecidableEq

structure Layout where
  rows : RowGeometryRAM.Layout
  rowHeaders : ℕ
  tagged : ℕ
  tagTable : ℕ
  labels : ℕ
  planes : ℕ
  planeTable : ℕ

abbrev E := Expr 19
abbrev idx : Fin 19 := 0
abbrev stop : Fin 19 := 1
abbrev one : Fin 19 := 2

def count (m u : ℕ) : Kind → ℕ
  | .strips => Sparse.oddStripCount m (wide u)
  | .planes => 6 * m
  | .tails => 3
  | _ => m

def args (l : Layout) (m u : ℕ) (k : Kind) : Fin 19 → ℕ :=
  ![0, count m u k, 1, m, u, l.rows.raw, l.rows.trials, l.rows.commits, l.rows.work, l.rows.scores,
    l.rows.counts, l.rows.picks, l.rowHeaders, l.tagged, l.tagTable, l.labels, l.planes, l.planeTable,
    l.rows.tails]

def expressions (kind : Kind) : List E :=
  let i := Expr.var idx
  let m := Expr.var 3
  let u := Expr.var 4
  let w := 159871 * u
  let d := 100000 * u
  let raw := Expr.var 5
  let trials := Expr.var 6
  let commits := Expr.var 7
  let scores := Expr.var 9
  let counts := Expr.var 10
  let picks := Expr.var 11
  match kind with
  | .strips =>
    let n := minimum w (m - i * w)
    let base := Expr.var 12 + minimum m (i * w) * 14
    [counts, counts + 3 * m, 0, 1, base, base + n * 14, 1]
  | .rows =>
    [scores, scores + 12, 0, 1, picks + i, trials + i * 540, trials + i * 540 + 540, 1,
      12, scores, 1, commits + i * 33, commits + i * 33 + 33, 1]
  | .tags =>
    let tbl := Expr.var 14 + 192 * (2 * (i / w % 2) + i / d % 2)
    [m, raw + i * m, Expr.var 13 + i * m, 1, 0, picks + i, tbl]
  | .planes =>
    let k := i / m
    let j := i % m
    let dst := Expr.var 16 + (k / 2) * (2 * m * m) + (k % 2) * m + j
    [0, m, Expr.var 15 + j * m, dst, 1, 2 * m, Expr.var 17 + k * 16, 1]
  | .parity => [i / w % 2]
  | .tails =>
    let cap := (26646 + 53290 * minimum i 1) * u
    let yes := 2 * (1 + 2 * minimum i 1)
    [0, (w + 1) * (cap + 2), (Expr.var 18) + i * ((w + 1) * (w + 2)), cap + 2, cap,
      yes, 12 - yes, 1]

theorem eval_strips (l : Layout) (m u i : ℕ) :
    recordAt (expressions .strips) idx (args l m u .strips) i =
      ((PrepRAM.fields (l.rowHeaders + StageRAM.firstRow m (wide u) i * 14) l.rows.counts
        m (StageRAM.height m (wide u) i)).map Prod.snd) := by
  simp [recordAt, recordWords, expressions, args, idx, Expr.eval, PrepRAM.fields,
    StageRAM.firstRow, StageRAM.height, wide]

theorem eval_rows (l : Layout) (m u i : ℕ) :
    recordAt (expressions .rows) idx (args l m u .rows) i =
      ((RowPassRAM.fields (RowGeometryRAM.layout l.rows m u i)).map Prod.snd) := by
  simp [recordAt, recordWords, expressions, args, idx, Expr.eval, RowPassRAM.fields, RowGeometryRAM.layout]

theorem eval_tags (l : Layout) (m u i : ℕ) :
    recordAt (expressions .tags) idx (args l m u .tags) i =
      ((TagPassRAM.fields m u l.rows.raw l.rows.picks l.tagged l.tagTable i).map Prod.snd) := by
  simp [recordAt, recordWords, expressions, args, idx, Expr.eval, TagPassRAM.fields,
    TagPassRAM.parityBase, RowGeometryRAM.parity_val, wide, dense]

theorem eval_planes (l : Layout) (m u : ℕ) (i : Fin (6 * m)) :
    recordAt (expressions .planes) idx (args l m u .planes) i.val =
      ((Rubik.Flat.Ternary.PlanesRAM.fields (Rubik.Flat.Ternary.PlanesRAM.layout l.labels l.planes l.planeTable
        ((Rubik.Flat.Ternary.PlanesRAM.fieldAt m) i).1 ((Rubik.Flat.Ternary.PlanesRAM.fieldAt m) i).2)).map Prod.snd) := by
  have h₀ : ((Rubik.Flat.Ternary.PlanesRAM.fieldAt m) i).1.1.val = i.val / m / 2 := rfl
  have h₁ : ((Rubik.Flat.Ternary.PlanesRAM.fieldAt m) i).1.2.val = i.val / m % 2 := rfl
  have h₂ : ((Rubik.Flat.Ternary.PlanesRAM.fieldAt m) i).2.val = i.val % m := rfl
  have h₃ : (Rubik.Flat.Ternary.PlanesRAM.fieldID ((Rubik.Flat.Ternary.PlanesRAM.fieldAt m) i).1).val = i.val / m :=
    congrArg Fin.val ((finProdFinEquiv (m := 3) (n := 2)).apply_symm_apply ((finProdFinEquiv (m := 6) (n := m)).symm i).1)
  simp [recordAt, recordWords, expressions, args, idx, Expr.eval, Rubik.Flat.Ternary.PlanesRAM.fields,
    Rubik.Flat.Ternary.PlanesRAM.layout, Rubik.Flat.Ternary.PlanesRAM.planeBase, h₀, h₁, h₂, h₃]

theorem eval_parity (l : Layout) (m u i : ℕ) :
    recordAt (expressions .parity) idx (args l m u .parity) i =
      [(Conjugated.parity (i / wide u)).toNat] := by
  simp [recordAt, recordWords, expressions, args, idx, Expr.eval, RowGeometryRAM.parity_val, wide]

theorem eval_tails (l : Layout) (m u : ℕ) (i : Fin 3) :
    recordAt (expressions .tails) idx (args l m u .tails) i.val =
      ((TailTablesRAM.fields l.rows.tails u i).map Prod.snd) := by
  fin_cases i <;>
    simp [recordAt, recordWords, expressions, args, idx, Expr.eval, TailTablesRAM.fields,
      TailTablesRAM.tableBase, TailTablesRAM.slotSize, Rubik.Flat.Ternary.TailTableRAM.length,
      cap, wide, RowSelection.yes, rateFactor]


theorem bounds (k : Kind) (e : E) (he : e ∈ expressions k) :
    e.Arithmetic ∧ e.size ≤ 64 ∧ e.literalMax ≤ 159871 := by
  have h : (expressions k).all (fun e => decide (e.Arithmetic ∧ e.size ≤ 64 ∧ e.literalMax ≤ 159871)) = true := by
    cases k <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

def template (k : Kind) : Template 19 64 :=
  ⟨expressions k, fun e he => (bounds k e he).2.1, fun e he => (bounds k e he).1⟩

abbrev dest : Fin 84 := Template.dest 19 64

theorem exec {W m u out bound : ℕ} (l : Layout) (k : Kind) (x : Data 84)
    (hfit : Fits W ((bound + 2) ^ 64)) (hb : ∀ i, args l m u k i ≤ bound)
    (hc : 159871 ≤ bound) (haddr : Fits W (out + count m u k * (expressions k).length))
    (hzero : x.regs ⟨0, by decide⟩ = 0)
    (hread : ∀ i : Fin 19, i.val ≠ 0 → x.regs (Fin.castLE (by decide) i) = args l m u k i)
    (hd : x.regs dest = out) :
    ∃ y, ExecWithin W (template k).code x y ((recordCost (expressions k) + 3) * (6 * m + 3) + 2) ∧
      (∀ i < count m u k, Block.HoldsList (out + i * (expressions k).length)
        (recordAt (expressions k) idx (args l m u k) i) y.mem) ∧
      ∀ p, p < out ∨ out + count m u k * (expressions k).length ≤ p → y.mem p = x.mem p := by
  obtain ⟨y, hy, hyWords, hyMem⟩ := Template.exec (template k) x (args l m u k)
    rfl rfl hzero hread hd haddr hb (fun e he => ((bounds _ e he).2.2).trans hc) hfit (by decide)
  have hh : count m u k ≤ 6 * m + 3 := by
    have hdiv := Nat.div_le_self m (wide u)
    have hn := (Sparse.oddStripCount_bounds m (wide u)).2
    cases k <;> simp only [count] <;> omega
  exact ⟨y, hy.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _),
    fun i hi => hyWords ⟨i, hi⟩, hyMem⟩

end Rubik.Flat.FourChoice.LinearGeometryRAM
