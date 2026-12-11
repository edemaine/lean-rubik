module

public import Rubik.RAMGeometryRecords
public import Rubik.FlatFourChoiceRoutePassRAM
import Mathlib.Tactic

/-! Generate the fixed-format routing records from the board dimensions
and buffer addresses. Each record describes one padded column block. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RouteGeometryRAM

open Cslib.WordRAM RAMGeometryExpr BlockTable

attribute [local irreducible] blockSize

structure Layout where
  board : ℕ
  source : ℕ
  digits : ℕ
  labels : ℕ
  identity : ℕ
  allowedTable : ℕ
  maskTable : ℕ
  routeTable : ℕ

def routeLayout {m u : ℕ} (l : Layout) (a : RoutePassRAM.BlockID m u) : GatherRouteRAM.Layout :=
  let start := GatherRouteRAM.startRow u a.1.val a.2.2
  ⟨⟨GatherRouteRAM.height m u a.1.val a.2.2, l.source, l.digits, RoutePassRAM.outputSlot l.labels a,
    l.allowedTable, l.maskTable, l.routeTable⟩, l.board + start * m + a.2.1.val, m, l.identity⟩

abbrev E := Expr 14
abbrev idx : Fin 14 := 0
abbrev stop : Fin 14 := 1
abbrev one : Fin 14 := 2

def args (l : Layout) (m u : ℕ) : Fin 14 → ℕ :=
  ![0, RoutePassRAM.count m u, 1, m, wide u, blocks u, l.board, l.source, l.digits, l.labels,
    l.identity, l.allowedTable, l.maskTable, l.routeTable]

def expressions : List E :=
  let i := Expr.var idx
  let m := Expr.var 3
  let wide := Expr.var 4
  let blocks := Expr.var 5
  let board := Expr.var 6
  let src := Expr.var 7
  let digit := Expr.var 8
  let labels := Expr.var 9
  let id := Expr.var 10
  let allowed := Expr.var 11
  let masks := Expr.var 12
  let route := Expr.var 13
  let B := Expr.constant blockSize
  let t := i / (m * blocks)
  let j := (i % (m * blocks)) / blocks
  let b := (i % (m * blocks)) % blocks
  let start := t * wide + b * B
  let n := minimum B (minimum (m - start) (wide - b * B))
  let out := labels + j * m + start
  [0, n, board + start * m + j, src, m, 1, id, 1,
   src + n, B - n, 64, 1, 0, B, src, digit, allowed, 1,
   0, B, digit, 1, 65536, 1, 1, 0, masks,
   0, n, src, out, route, 1, 16]

private theorem eval_fields {m u : ℕ} (l : Layout) (i : Fin (RoutePassRAM.count m u)) :
    recordAt expressions idx (args l m u) i.val =
      ((RoutePassRAM.fields (routeLayout l ((RoutePassRAM.blockAt m u) i))).map Prod.snd) := by
  have ht : ((RoutePassRAM.blockAt m u) i).1.val = i.val / (m * blocks u) := rfl
  have hj : ((RoutePassRAM.blockAt m u) i).2.1.val = (i.val % (m * blocks u)) / blocks u := rfl
  have hb : ((RoutePassRAM.blockAt m u) i).2.2.val = (i.val % (m * blocks u)) % blocks u := rfl
  simp [expressions, recordAt, recordWords, Expr.eval, args, idx, RoutePassRAM.fields, routeLayout,
    RoutePassRAM.outputSlot, GatherRouteRAM.height, GatherRouteRAM.startRow, ht, hj, hb]

private theorem expr_bound (e : E) (he : e ∈ expressions) :
    e.Arithmetic ∧ e.size ≤ 128 ∧ e.literalMax ≤ blockSize := by
  have h : expressions.all (fun e => decide (e.Arithmetic ∧ e.size ≤ 128 ∧ e.literalMax ≤ blockSize)) = true := by
    unfold expressions blockSize
    decide
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

abbrev dest : Fin 143 := 142
def code : Code .standard 143 :=
  streamCode (Fin.castLE (by decide) idx) (Fin.castLE (by decide) stop) dest (Fin.castLE (by decide) one)
    expressions (fun e he => by have := (expr_bound e he).2.1; omega)

theorem exec {m u W out bound : ℕ} (l : Layout) (x : Data 143)
    (hw : wide u ≤ m) (hu : 64 ≤ u) (hblock : blockSize ≤ bound)
    (hbound : ∀ i, args l m u i ≤ bound)
    (hfit : Fits W ((bound + 2) ^ 128))
    (hspace : Fits W (out + RoutePassRAM.count m u * 34))
    (hidx : x.regs (Fin.castLE (by decide) idx) = 0)
    (hread : ∀ i : Fin 14, i ≠ idx → x.regs (Fin.castLE (by decide) i) = args l m u i)
    (hd : x.regs dest = out) :
    ∃ y, ExecWithin W code x y ((recordCost expressions + 3) * (6 * m ^ 2) + 2) ∧
      (∀ i : Fin (RoutePassRAM.count m u), Block.HoldsList (out + i.val * 34)
        ((RoutePassRAM.fields (routeLayout l ((RoutePassRAM.blockAt m u) i))).map Prod.snd) y.mem) ∧
      ∀ a, a < out ∨ out + RoutePassRAM.count m u * 34 ≤ a → y.mem a = x.mem a := by
  let n := RoutePassRAM.count m u
  have hn : n ≤ bound := hbound stop
  have ha : Fits W n := hfit.of_le (hn.trans
    ((show bound ≤ bound + 2 by omega).trans (Nat.le_self_pow (by decide) _)))
  have hs (j : ℕ) (hj : j < n) (e : E) (he : e ∈ expressions) :
      e.Safe W (Function.update (args l m u) idx j) := by
    obtain ⟨har, hsz, hmax⟩ := expr_bound e he
    have hargs (i : Fin 14) : (Function.update (args l m u) idx j) i ≤ bound := by
      by_cases he : i = idx
      · subst i; rw [Function.update_self]; omega
      · rw [Function.update_of_ne he]; exact hbound i
    exact Expr.safe_of_bound har _ bound hargs (hmax.trans hblock)
      (hfit.of_le (Nat.pow_le_pow_right (by omega) hsz))
  have hlen : expressions.length = 34 := rfl
  obtain ⟨y, hy, hyWords, hyMem, _⟩ := stream_exec (n := n) idx stop one dest expressions x
    (by decide) (args l m u) (by decide) (by decide) (by decide)
    (fun e he => by have := (expr_bound e he).2.1; change 14 + e.size ≤ 142; omega)
    hidx hread rfl rfl hd (by change Fits W (out + n * expressions.length); rwa [hlen]) ha hs
  have hcount : n ≤ 6 * m ^ 2 := by
    have hB : 1 ≤ blockSize := by unfold blockSize; decide
    have hb := padded_width_le hu
    have hp := strip_count_mul_width_le hw
    calc
      _ ≤ n * blockSize := Nat.le_mul_of_pos_right _ hB
      _ = m * (Sparse.oddStripCount m (wide u) * (blocks u * blockSize)) := by unfold n RoutePassRAM.count; ring
      _ ≤ m * (Sparse.oddStripCount m (wide u) * (2 * wide u)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
      _ = (2 * m) * (Sparse.oddStripCount m (wide u) * wide u) := by ring
      _ ≤ (2 * m) * (3 * m) := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  refine ⟨y, hy.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcount) _), ?_, ?_⟩
  · intro i
    have hlen' (j : ℕ) : (recordAt expressions idx (args l m u) j).length = 34 := by
      simp [recordAt, recordWords, hlen]
    let k : Fin (List.range n).length := ⟨i.val, by rw [List.length_range]; exact i.isLt⟩
    have hh := (RAMDescriptorWriter.holds_records_iff _ hlen').mp hyWords k
    have hk : (List.range n).get k = i.val := by simp [k]
    rw [hk] at hh
    rw [← eval_fields l i]
    exact hh
  · simpa only [hlen] using hyMem

end Rubik.Flat.FourChoice.RouteGeometryRAM
