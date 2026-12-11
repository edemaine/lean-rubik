module

public import Rubik.RAMGeometryRecords
public import Rubik.FlatFourChoicePrepRAM
public import Rubik.FlatFourChoiceTailTablesRAM
import Mathlib.Tactic

/-! Arithmetic layout for the row choices, including the remaining
length used to address each conditional-score table. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RowGeometryRAM

open Cslib.WordRAM RAMGeometryExpr

structure Layout where
  raw : ℕ
  trials : ℕ
  commits : ℕ
  work : ℕ
  scores : ℕ
  counts : ℕ
  flags : ℕ
  tails : ℕ
  picks : ℕ

def remaining (m u i : ℕ) : ℕ := min m ((i / wide u + 1) * wide u) - (i + 1)

def flagOffset (u i : ℕ) : ℕ := 576 * (2 * (i / wide u % 2) + i / dense u % 2)

def layout (l : Layout) (m u i : ℕ) : RowStepRAM.Layout :=
  let flag := l.flags + flagOffset u i
  ⟨⟨m, l.raw + i * m, l.trials + i * 540, l.work, l.scores, fun k => l.counts + k.val * m,
    fun a k => flag + 16 * k.val + 48 * a.val,
    fun k => TailTablesRAM.tableBase l.tails u k + remaining m u i * (cap k u + 2)⟩,
    l.counts, flag, l.commits + i * 33, l.picks + i⟩

theorem parity_val (i : ℕ) : (Conjugated.parity i).toNat = i % 2 := by
  have h := Nat.mod_lt i (by decide : 0 < 2)
  unfold Conjugated.parity
  by_cases he : i % 2 = 1 <;> simp [he]
  omega

theorem remaining_eq {m u : ℕ} (hu : 0 < u) (t : PrepRAM.Strip m u)
    (i : Fin (PrepRAM.StripRows m u t).length) :
    remaining m u ((PrepRAM.StripRows m u t).get i).val =
      (PrepRAM.StripRows m u t).length - (i.val + 1) := by
  let r := (PrepRAM.StripRows m u t).get i
  have hr := PrepRAM.rowOf_get i
  change r.val = StageRAM.firstRow m (wide u) t.val + i.val at hr
  have hlen := PrepRAM.rows_length m (wide u) t.val
  have hi : i.val < StageRAM.height m (wide u) t.val := i.isLt.trans_le hlen.le
  have ht := StageRAM.firstRow_height_le m (wide u) t.val
  have hb : StageRAM.firstRow m (wide u) t.val = t.val * wide u := by
    unfold StageRAM.firstRow StageRAM.height at *
    omega
  rw [hb] at hr
  have hw : 0 < wide u := by unfold wide; omega
  have hdiv : r.val / wide u = t.val := by
    rw [hr, Nat.mul_comm t.val (wide u), Nat.mul_add_div hw,
      Nat.div_eq_of_lt (hi.trans_le (StageRAM.height_le ..)), Nat.add_zero]
  unfold remaining
  rw [show ((PrepRAM.StripRows m u t).get i).val / wide u = _ from hdiv, Nat.add_mul, Nat.one_mul,
    show ((PrepRAM.StripRows m u t).get i).val = _ from hr]
  have hm : t.val * wide u ≤ m := by
    have hs := r.isLt
    rw [hr] at hs
    omega
  have he : min m (t.val * wide u + wide u) = t.val * wide u + min (wide u) (m - t.val * wide u) := by
    omega
  rw [he]
  have hn : (PrepRAM.StripRows m u t).length = min (wide u) (m - t.val * wide u) := hlen
  omega

abbrev E := Expr 14
abbrev idx : Fin 14 := 0
abbrev stop : Fin 14 := 1
abbrev one : Fin 14 := 2

def args (l : Layout) (m u n : ℕ) : Fin 14 → ℕ :=
  ![0, n, 1, m, u, l.raw, l.trials, l.commits, l.work, l.scores, l.counts, l.flags, l.tails, l.picks]


def trialExpressions : List E :=
  let n := Expr.var idx
  let m := Expr.var 3
  let u := Expr.var 4
  let row := n / 36
  let a := (n % 36) / 3
  let k := n % 3
  let w := 159871 * u
  let d := 100000 * u
  let cap := (26646 + 53290 * minimum k 1) * u
  let work := Expr.var 8
  let counts := Expr.var 10 + k * m
  let flag := (Expr.var 11) + 576 * (2 * (row / w % 2) + row / d % 2) + 16 * k + 48 * a
  let remain := minimum m ((row / w + 1) * w) - (row + 1)
  let tail := Expr.var 12 + k * ((w + 1) * (w + 2)) + remain * (cap + 2)
  [0, m, Expr.var 5 + row * m, work, flag, 1, 0, m, counts, work, tail, cap + 1, 1, 0, Expr.var 9 + a]

def commitExpressions : List E :=
  let n := Expr.var idx
  let m := Expr.var 3
  let u := Expr.var 4
  let row := n / 3
  let k := n % 3
  let flag := Expr.var 11 + 576 * (2 * (row / (159871 * u) % 2) + row / (100000 * u) % 2) + 16 * k
  let work := Expr.var 8
  [flag, m, Expr.var 5 + row * m, work, 1, 0, m, Expr.var 10 + k * m, work, 1, 0]


private theorem cap_eq (u : ℕ) (k : Fin 3) : (26646 + 53290 * min k.val 1) * u = cap k u := by
  fin_cases k <;> rfl

theorem eval_trial (l : Layout) (m u n i : ℕ) (b : Fin 36) :
    recordAt trialExpressions idx (args l m u n) (i * 36 + b.val) =
      ((Rubik.Flat.Ternary.CandidateScanRAM.fields (RowChoiceRAM.trial (layout l m u i).row u (remaining m u i) b)).map Prod.snd) := by
  obtain ⟨⟨a, k⟩, rfl⟩ := (finProdFinEquiv (m := 12) (n := 3)).surjective b
  let j := i * 36 + (k.val + 3 * a.val)
  have hkle := k.isLt
  have hale := a.isLt
  have hlt : k.val + 3 * a.val < 36 := by omega
  have hdiv : j / 36 = i := by
    unfold j
    rw [Nat.mul_comm i 36, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hmod : j % 36 = k.val + 3 * a.val := by
    unfold j
    rw [Nat.mul_comm i 36, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have ha : (j % 36) / 3 = a.val := by
    rw [hmod, Nat.mul_comm 3 a.val, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hkle, Nat.zero_add]
  have hk : j % 3 = k.val := by
    unfold j
    omega
  change recordAt trialExpressions idx (args l m u n) j = _
  simp [trialExpressions, recordAt, recordWords, Expr.eval, args, idx, hdiv, ha, hk,
    cap_eq, layout, Rubik.Flat.Ternary.CandidateScanRAM.fields, RowChoiceRAM.trial, remaining, flagOffset,
    TailTablesRAM.tableBase, TailTablesRAM.slotSize, Rubik.Flat.Ternary.TailTableRAM.length, wide, dense]

theorem eval_commit (l : Layout) (m u n i : ℕ) (k : Fin 3) :
    recordAt commitExpressions idx (args l m u n) (i * 3 + k.val) =
      ((Rubik.Flat.Ternary.CommitScanRAM.fields (RowStepRAM.commitLayout (layout l m u i)) k).map Prod.snd) := by
  let j := i * 3 + k.val
  have hdiv : j / 3 = i := by have := k.isLt; unfold j; omega
  have hmod : j % 3 = k.val := by have := k.isLt; unfold j; omega
  change recordAt commitExpressions idx (args l m u n) j = _
  simp [commitExpressions, recordAt, recordWords, Expr.eval, args, idx, hdiv, hmod, layout,
    Rubik.Flat.Ternary.CommitScanRAM.fields, RowStepRAM.commitLayout, flagOffset, wide, dense]


theorem trial_bound (e : E) (he : e ∈ trialExpressions) :
    e.Arithmetic ∧ e.size ≤ 256 ∧ e.literalMax ≤ 159871 := by
  have h : trialExpressions.all (fun e => decide (e.Arithmetic ∧ e.size ≤ 256 ∧ e.literalMax ≤ 159871)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

theorem commit_bound (e : E) (he : e ∈ commitExpressions) :
    e.Arithmetic ∧ e.size ≤ 256 ∧ e.literalMax ≤ 159871 := by
  have h : commitExpressions.all (fun e => decide (e.Arithmetic ∧ e.size ≤ 256 ∧ e.literalMax ≤ 159871)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

def trialTemplate : Template 14 256 :=
  ⟨trialExpressions, fun e he => (trial_bound e he).2.1, fun e he => (trial_bound e he).1⟩

def commitTemplate : Template 14 256 :=
  ⟨commitExpressions, fun e he => (commit_bound e he).2.1, fun e he => (commit_bound e he).1⟩

abbrev dest : Fin 271 := Template.dest 14 256

structure Registers (l : Layout) (m u count : ℕ) (x : Data 271) : Prop where
  start : x.regs ⟨0, by decide⟩ = 0
  args_eq : ∀ i : Fin 14, i.val ≠ 0 → x.regs (Fin.castLE (by decide) i) = args l m u count i

theorem trial_exec {W m u bound : ℕ} (l : Layout) (x : Data 271)
    (h : Registers l m u (m * 36) x) (hd : x.regs dest = l.trials)
    (hfit : Fits W ((bound + 2) ^ 256)) (hb : ∀ i, args l m u (m * 36) i ≤ bound)
    (hc : 159871 ≤ bound) (haddr : Fits W (l.trials + m * 540)) :
    ∃ y, ExecWithin W trialTemplate.code x y ((recordCost trialExpressions + 3) * (m * 36) + 2) ∧
      (∀ i : Fin m, Block.HoldsList (l.trials + i.val * 540)
        (RowChoiceRAM.trialWords (layout l m u i.val).row u (remaining m u i.val)) y.mem) ∧
      ∀ p, p < l.trials ∨ l.trials + m * 540 ≤ p → y.mem p = x.mem p := by
  have hh : (m * 36) * 15 = m * 540 := by ring
  obtain ⟨y, hy, hyWords, hyMem⟩ := Template.exec trialTemplate x (args l m u (m * 36)) rfl rfl
    h.start h.args_eq hd (by change Fits W (l.trials + (m * 36) * 15); rwa [hh]) hb
    (fun e he => ((trial_bound e he).2.2).trans hc) hfit (by decide)
  refine ⟨y, hy, ?_, ?_⟩
  · intro i
    unfold RowChoiceRAM.trialWords
    apply (RAMDescriptorWriter.holds_records_iff (s := 15) _ (fun _ => rfl)).mpr
    intro k
    let t : Fin 36 := ⟨k.val, by have := k.isLt; simpa only [List.length_finRange] using this⟩
    have ht : i.val * 36 + t.val < m * 36 := by
      have hd := Nat.mul_le_mul_right 36 (show i.val + 1 ≤ m from i.isLt)
      rw [Nat.add_mul, Nat.one_mul] at hd
      have := t.isLt
      omega
    have hw := hyWords ⟨i.val * 36 + t.val, ht⟩
    change Block.HoldsList (l.trials + (i.val * 36 + t.val) * 15)
      (recordAt trialExpressions idx (args l m u (m * 36)) (i.val * 36 + t.val)) y.mem at hw
    rw [eval_trial] at hw
    have he : (List.finRange 36).get k = t := by apply Fin.ext; simp [t]
    rw [he]
    have he : l.trials + (i.val * 36 + t.val) * 15 = l.trials + i.val * 540 + k.val * 15 := by
      change l.trials + (i.val * 36 + k.val) * 15 = _
      ring
    exact he ▸ hw
  · change ∀ p, p < l.trials ∨ l.trials + (m * 36) * 15 ≤ p → y.mem p = x.mem p at hyMem
    rwa [hh] at hyMem

theorem commit_exec {W m u bound : ℕ} (l : Layout) (x : Data 271)
    (h : Registers l m u (m * 3) x) (hd : x.regs dest = l.commits)
    (hfit : Fits W ((bound + 2) ^ 256)) (hb : ∀ i, args l m u (m * 3) i ≤ bound)
    (hc : 159871 ≤ bound) (haddr : Fits W (l.commits + m * 33)) :
    ∃ y, ExecWithin W commitTemplate.code x y ((recordCost commitExpressions + 3) * (m * 3) + 2) ∧
      (∀ (i : Fin m) (k : Fin 3), Block.HoldsList (l.commits + i.val * 33 + k.val * 11)
        ((Rubik.Flat.Ternary.CommitScanRAM.fields (RowStepRAM.commitLayout (layout l m u i.val)) k).map Prod.snd) y.mem) ∧
      ∀ p, p < l.commits ∨ l.commits + m * 33 ≤ p → y.mem p = x.mem p := by
  have hh : (m * 3) * 11 = m * 33 := by ring
  obtain ⟨y, hy, hyWords, hyMem⟩ := Template.exec commitTemplate x (args l m u (m * 3)) rfl rfl
    h.start h.args_eq hd (by change Fits W (l.commits + (m * 3) * 11); rwa [hh]) hb
    (fun e he => ((commit_bound e he).2.2).trans hc) hfit (by decide)
  refine ⟨y, hy, ?_, ?_⟩
  · intro i k
    have ht : i.val * 3 + k.val < m * 3 := by have := i.isLt; have := k.isLt; omega
    have hw := hyWords ⟨i.val * 3 + k.val, ht⟩
    change Block.HoldsList (l.commits + (i.val * 3 + k.val) * 11)
      (recordAt commitExpressions idx (args l m u (m * 3)) (i.val * 3 + k.val)) y.mem at hw
    rw [eval_commit] at hw
    have he : l.commits + (i.val * 3 + k.val) * 11 = l.commits + i.val * 33 + k.val * 11 := by ring
    exact he ▸ hw
  · change ∀ p, p < l.commits ∨ l.commits + (m * 3) * 11 ≤ p → y.mem p = x.mem p at hyMem
    rwa [hh] at hyMem

end Rubik.Flat.FourChoice.RowGeometryRAM
