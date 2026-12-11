module

public import Rubik.FlatJointOddInputRAM
public import Rubik.FlatFourChoiceOddPrefix
import all Rubik.FlatFourChoiceOddPrefix
import all Rubik.FlatOdd
import Mathlib.Tactic

/-! Eight scans write the cross correction before the interior solver. -/

@[expose] public section

namespace Rubik.Flat.JointRouting.SolverRAM

open Cslib.WordRAM RAMGeometryExpr
open Rubik.Flat.Odd.FourChoiceRAM
open Ternary.GroupedRAM (rowTag colTag)

inductive CrossScan
  | pivot | row (b : Bool) | col (b : Bool)
  | lowRows | highRows | lowCols

def crossScans : List CrossScan :=
  [.pivot, .row false, .row true, .col false, .col true, .lowRows, .highRows, .lowCols]

def crossMoves {m : ℕ} (q : Odd.State m) (w : ℕ) : CrossScan → List (Odd.Move m)
  | .pivot => PrefixRAM.selected q 0 .pivot
  | .row b => PrefixRAM.selected q 0 (.rows b)
  | .col b => PrefixRAM.selected q 0 (.cols b)
  | .lowRows => (Emit.afterWord m w 7 false).map Odd.liftMove
  | .highRows => (PrefixRAM.rowsAt true (fun _ : Fin m => true)).map Odd.Move.row
  | .lowCols => (PrefixRAM.rowsAt false (fun _ : Fin m => true)).map Odd.Move.col

def crossWord {m : ℕ} (q : Odd.State m) (w : ℕ) :=
  crossScans.flatMap (crossMoves q w)

theorem crossWord_effect {m : ℕ} (q : Odd.State m) (w : ℕ) :
    Odd.execute (crossWord q w) q =
      Odd.execute ((Odd.jointShift w).map Odd.liftMove) (Odd.execute (Odd.crossPrep q) q) := by
  have hr (z : Odd.State m) : Odd.execute (crossMoves q w .highRows) z =
      Odd.execute ((rowWord (J := Fin m) true Finset.univ).map Odd.liftMove) z := by
    funext i j
    simp [crossMoves, Odd.run_rows _ (PrefixRAM.rowsAt_nodup ..), Odd.lift_rowWord, PrefixRAM.rowsAt_mem]
  have hc (z : Odd.State m) : Odd.execute (crossMoves q w .lowCols) z =
      Odd.execute ((colWord (I := Fin m) false Finset.univ).map Odd.liftMove) z := by
    funext i j
    simp [crossMoves, Odd.run_cols _ (PrefixRAM.rowsAt_nodup ..), Odd.lift_colWord, PrefixRAM.rowsAt_mem]
  have hl (z : Odd.State m) : Odd.execute (crossMoves q w .lowRows) z =
      Odd.execute ((rowWord (J := Fin m) false
        (Finset.univ.filter fun i : Fin m => Conjugated.parity (i.val / w))).map Odd.liftMove) z := by
    simp only [crossMoves, Odd.after_lift, joint_afterFlag]
  have hp := PrefixRAM.cross_effect q 0
  simp only [PrefixRAM.crossScans, List.flatMap_cons, List.flatMap_nil, List.append_nil, Odd.execute_append] at hp
  simp only [crossWord, crossScans, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Odd.execute_append, hl, hr, hc, Odd.jointShift, List.map_append]
  unfold crossMoves
  rw [hp]

def crossLen (m : ℕ) : CrossScan → ℕ
  | .pivot => 1
  | _ => m

theorem crossMoves_length_le {m : ℕ} (q : Odd.State m) (w : ℕ) (k : CrossScan) :
    (crossMoves q w k).length ≤ crossLen m k := by
  have h (b : Bool) (p : Fin m → Bool) : (PrefixRAM.rowsAt b p).length ≤ m := by
    simpa [PrefixRAM.rowsAt] using List.length_filter_le p (List.finRange m)
  cases k with
  | pivot => cases hq : q none none <;> simp [crossMoves, PrefixRAM.selected, PrefixRAM.pivotWord, crossLen, hq]
  | row b | col b => simpa only [crossMoves, PrefixRAM.selected, crossLen, List.length_map] using h b _
  | lowRows =>
    simpa [crossMoves, crossLen, Emit.afterWord, Emit.afterRows] using
      List.length_filter_le (fun i : Fin m => Emit.afterFlag w 7 i.val false) (List.finRange m)
  | highRows | lowCols => simpa only [crossMoves, crossLen, List.length_map] using h _ _

theorem crossWord_length {m : ℕ} (q : Odd.State m) (w : ℕ) :
    (crossWord q w).length ≤ 7 * m + 1 := by
  have h : (crossScans.map fun k => (crossMoves q w k).length).sum ≤ (crossScans.map (crossLen m)).sum := by
    induction crossScans with
    | nil => simp
    | cons k ks ih => simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (crossMoves_length_le q w k) ih
  rw [crossWord, List.length_flatMap]
  exact h.trans (by
    simp only [crossScans, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, crossLen]
    omega)

def crossLayout (t m : ℕ) (b : Bool) (k : CrossScan) : Ternary.MoveScanRAM.Layout :=
  let l : PrefixRAM.Layout := ⟨oddPivot t m, oddRows t m, oddCols t m, flags t m, 0⟩
  match k with
  | .pivot => PrefixRAM.scanLayout l m b .pivot
  | .row s => PrefixRAM.scanLayout l m b (.rows s)
  | .col s => PrefixRAM.scanLayout l m b (.cols s)
  | .lowRows => AfterRAM.scan m (flags t m) false
  | .highRows => ⟨m, oddPivot t m, 0, b.toNat, 36 + rowTag, 36⟩
  | .lowCols => ⟨m, oddPivot t m, 0, b.toNat, 18 + colTag false, 18⟩

theorem crossScan_words {t m : ℕ} (q : Odd.State m) (k : CrossScan) (mem : ℕ → ℕ)
    (hc : OddColors t q mem) (hf : ∀ i < m, mem (flags t m + i) = (Conjugated.parity (i / wFor t m)).toNat) :
    Ternary.MoveScanRAM.moves (crossLayout t m (q none none) k) mem =
      (crossMoves q (wFor t m) k).map PrefixRAM.encodeMove := by
  cases k with
  | pivot =>
    exact PrefixRAM.cross_moves_match _ q 0 mem hc.pivot hc.rowBit hc.colBit .pivot (by simp [PrefixRAM.crossScans])
  | row b =>
    exact PrefixRAM.cross_moves_match _ q 0 mem hc.pivot hc.rowBit hc.colBit (.rows b)
      (by cases b <;> simp [PrefixRAM.crossScans])
  | col b =>
    exact PrefixRAM.cross_moves_match _ q 0 mem hc.pivot hc.rowBit hc.colBit (.cols b)
      (by cases b <;> simp [PrefixRAM.crossScans])
  | lowRows =>
    simp only [crossLayout, crossMoves, List.map_map, Function.comp_def, PrefixRAM.encode_lift]
    exact AfterRAM.scan_words (m := m) (w := wFor t m) (k := 7) (base := flags t m) false mem
      (by simpa only [joint_afterFlag] using hf)
  | highRows | lowCols =>
    simp only [crossMoves, PrefixRAM.rowsAt, List.filter_true, List.map_map, crossLayout]
    unfold Ternary.MoveScanRAM.moves
    rw [← Ternary.GroupedRAM.finRange_values, List.flatMap_map, List.map_eq_flatMap]
    apply List.flatMap_congr
    intro i _
    simp [Ternary.MoveScanRAM.record, Ternary.MoveScanRAM.sourceAt, Ternary.MoveScanRAM.moveAt,
      hc.pivot, Function.comp_def, PrefixRAM.encodeMove, Ternary.GroupedRAM.encodeMove]
    ring


def crossArgs (b : Bool) (k : CrossScan) (i : Fin 13) : E :=
  let pivot := exprBase 7 + 1024
  let fields : List E := match k with
    | .pivot => [1, pivot, 0, 1, .constant rowTag, 0]
    | .row s => [dim, exprBase 5 + .constant s.toNat, 2, 1, .constant (18 * (s.toNat + 1) + rowTag), 36]
    | .col s => [dim, exprBase 6 + .constant (if b then !s else s).toNat, 2,
        .constant (!b).toNat, .constant (18 + colTag s), 18]
    | .lowRows => [dim, exprBase 2, 1, 1, .constant (18 + rowTag), 36]
    | .highRows => [dim, pivot, 0, .constant b.toNat, .constant (36 + rowTag), 36]
    | .lowCols => [dim, pivot, 0, .constant b.toNat, .constant (18 + colTag false), 18]
  ([0] ++ fields ++ [0, 1])[i.val]?.getD 0

theorem cross_good (b : Bool) (k : CrossScan) (i : Fin 13) : Good (crossArgs b k i) := by
  cases b <;> cases k <;> first | (fin_cases i <;> decide) | (rename_i s; cases s <;> fin_cases i <;> decide)

def crossScanCode (b : Bool) (k : CrossScan) : Code .standard R :=
  call (by decide) (some Ternary.MoveScanRAM.output) (crossArgs b k) (Good.sized (cross_good b k))
    Ternary.MoveScanRAM.code

private theorem crossSource_lt {t m : ℕ} (b : Bool) (k : CrossScan)
    (i : ℕ) (hi : i < (crossLayout t m b k).length) :
    Ternary.MoveScanRAM.sourceAt (crossLayout t m b k) i < out t m := by
  have h₂ : base t m 2 + m ≤ base t m 9 := (flags_end t m).trans (base_mono t m (by decide))
  have h₅ : base t m 5 + 2 * m ≤ base t m 6 := span_poly (by nlinarith)
  have h₆ : base t m 6 + 2 * m ≤ base t m 7 := span_poly (by nlinarith)
  have h₇ : base t m 7 + 1024 ≤ base t m 8 := span_poly (by nlinarith)
  have h₈ : base t m 8 < base t m 9 := by
    change base t m 8 < base t m (8 + 1)
    rw [← base_add t m 8]
    have := pitch_large t m
    omega
  have h₆' := (base_mono t m (show 6 ≤ 8 by decide)).trans_lt h₈
  have h₇' := (base_mono t m (show 7 ≤ 8 by decide)).trans_lt h₈
  cases k <;>
    simp only [crossLayout, PrefixRAM.scanLayout, AfterRAM.scan, Ternary.MoveScanRAM.sourceAt,
      Nat.mul_zero, Nat.mul_one, Nat.add_zero, oddRows, oddCols, oddPivot, oddTable, flags, out] at hi ⊢
  all_goals first | omega | (rename_i s; cases b <;> cases s <;> simp at * <;> omega)


theorem crossScan_exec {t m : ℕ} (ht : 0 < t) (q : Odd.State m) (k : CrossScan)
    (x : Data R) (hx : Reads t m x) (hc : OddColors t q x.mem)
    (hf : ∀ i < m, x.mem (flags t m + i) = (Conjugated.parity (i / wFor t m)).toNat)
    (a : ℕ) (ha : x.regs dest = a) (hlo : out t m ≤ a) (hhi : a + crossLen m k ≤ limit t m) :
    let word := crossMoves q (wFor t m) k
    ∃ y, ExecWithin (wordWidth t m) (crossScanCode (q none none) k) x y (900 * (m + 1) ^ 2) ∧
      Reads t m y ∧ y.regs dest = a + word.length ∧
      Block.HoldsList a (word.map PrefixRAM.encodeMove) y.mem ∧
      ∀ i < a, y.mem i = x.mem i := by
  let b := q none none
  let l := crossLayout t m b k
  let word := crossMoves q (wFor t m) k
  have hl : l.length = crossLen m k := by cases k <;> rfl
  have hre : Fits (wordWidth t m) (a + l.length) := by rw [hl]; exact fits_addr hhi
  have hmove : Fits (wordWidth t m) (Ternary.MoveScanRAM.moveAt l l.length) := by
    apply fits_addr
    have hlim : 1024 * (m + 1) ^ 2 ≤ limit t m := by unfold limit base pitch; omega
    have hmax : 54 + m * 36 ≤ limit t m := (show 54 + m * 36 ≤ 1024 * (m + 1) ^ 2 by
      nlinarith [Nat.zero_le (m * m)]).trans hlim
    have ht₀ : rowTag ≤ 18 := by decide
    have ht₁ (s : Bool) : colTag s ≤ 18 := by cases s <;> decide
    have hf₀ := ht₁ false
    have hf₁ := ht₁ true
    cases k <;> try (rename_i s; cases s)
    all_goals simp [l, crossLayout, PrefixRAM.scanLayout, AfterRAM.scan, Ternary.MoveScanRAM.moveAt] <;> omega
  obtain ⟨y, hy, hyr, ⟨hyd, hyw, hyf⟩, _⟩ := call_exec (n := 13) (time := 11 * l.length + 2)
    (by decide) (some Ternary.MoveScanRAM.output) (crossArgs b k) (Good.sized (cross_good b k))
    Ternary.MoveScanRAM.code x hx (fun i => good_safe ht (cross_good b k i))
    (P := fun z => z.regs Ternary.MoveScanRAM.output = a + word.length ∧
      Block.HoldsList a (word.map PrefixRAM.encodeMove) z.mem ∧ ∀ i < a, z.mem i = x.mem i) (by
      intro z hzm hzargs hzout
      have hregs : Ternary.MoveScanRAM.Registers l z := by
        constructor
        all_goals rw [hzargs _ (by decide)]
        all_goals cases k <;> simp [crossArgs, l, crossLayout, PrefixRAM.scanLayout, AfterRAM.scan,
          Expr.eval, evalBase, oddPivot] <;> rfl
      obtain ⟨r, hr, hrd, hrw, hrf⟩ := Ternary.MoveScanRAM.exec l z hregs
        (hzargs Ternary.MoveScanRAM.index (by decide))
        ((hzout _ rfl).trans ha) (fun i hi => (crossSource_lt b k i hi).trans_le hlo) hmove hre
      rw [hzm, crossScan_words q k _ hc hf, List.length_map] at hrd
      rw [hzm, crossScan_words q k _ hc hf] at hrw
      exact ⟨r, hr, hrd, hrw, fun i hi => (hrf i (.inl hi)).trans (congrFun hzm i)⟩)
  have hcost := setupTime_le (by decide) (some Ternary.MoveScanRAM.output)
    (crossArgs b k) (Good.sized (cross_good b k))
  have hL : l.length ≤ m + 1 := by rw [hl]; cases k <;> simp [crossLen]
  refine ⟨y, hy.mono (by nlinarith), hyr, ?_, hyw, hyf⟩
  simpa [bank] using hyd


def crossCode (b : Bool) (ks : List CrossScan) : Code .standard R :=
  ks.foldr (fun k code => .seq (crossScanCode b k) code) (.op (.copy dest dest))

theorem cross_exec {t m : ℕ} (ht : 0 < t) (q : Odd.State m) (ks : List CrossScan)
    (x : Data R) (hx : Reads t m x) (hc : OddColors t q x.mem)
    (hf : ∀ i < m, x.mem (flags t m + i) = (Conjugated.parity (i / wFor t m)).toNat)
    (a : ℕ) (ha : x.regs dest = a) (hlo : out t m ≤ a)
    (hhi : a + (ks.map (crossLen m)).sum ≤ limit t m) :
    let word := ks.flatMap (crossMoves q (wFor t m))
    ∃ y, ExecWithin (wordWidth t m) (crossCode (q none none) ks) x y
        (ks.length * (900 * (m + 1) ^ 2) + 1) ∧
      Reads t m y ∧ y.regs dest = a + word.length ∧
      Block.HoldsList a (word.map PrefixRAM.encodeMove) y.mem ∧
      ∀ i < a, y.mem i = x.mem i := by
  induction ks generalizing x a with
  | nil =>
    have he : x.set dest (x.regs dest) = x := by cases x; simp [Data.set]
    refine ⟨x, ?_, hx, by simpa using ha, by simp [Block.holdsList_nil], fun _ _ => rfl⟩
    simpa only [crossCode, List.foldr_nil, List.length_nil, Nat.zero_mul, Nat.zero_add, he] using
      (ExecWithin.copy (B := .standard) (w := wordWidth t m) (x := x) (d := dest) (s := dest))
  | cons k ks ih =>
    let v := crossMoves q (wFor t m) k
    have hlen : v.length ≤ crossLen m k := crossMoves_length_le q _ k
    simp only [List.map_cons, List.sum_cons] at hhi
    obtain ⟨y, hy, hyr, hyd, hyw, hyf⟩ := crossScan_exec ht q k x hx hc hf a ha hlo (by omega)
    have hflags : ∀ i < m, y.mem (flags t m + i) = (Conjugated.parity (i / wFor t m)).toNat := by
      intro i hi
      have he := (flags_end t m).trans ((base_mono t m (by decide : 3 ≤ 9)).trans hlo)
      rw [hyf _ (by omega), hf i hi]
    obtain ⟨z, hz, hzr, hzd, hzw, hzf⟩ := ih y hyr (hc.congr fun i _ hi => hyf i (hi.trans_le hlo))
      hflags (a + v.length) hyd (by omega) (by omega)
    have hprev : Block.HoldsList a (v.map PrefixRAM.encodeMove) z.mem :=
      hyw.frame (fun i _ hi => hzf i (by simpa only [List.length_map] using hi))
    refine ⟨z, ?_, hzr, ?_, ?_, fun i hi => (hzf i (by omega)).trans (hyf i hi)⟩
    · simpa only [crossCode, List.foldr_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] using hy.seq hz
    · simpa only [List.flatMap_cons, List.length_append, Nat.add_assoc] using hzd
    · simp only [List.flatMap_cons, List.map_append]
      exact hprev.append (by simpa only [List.length_map] using hzw)

end Rubik.Flat.JointRouting.SolverRAM
