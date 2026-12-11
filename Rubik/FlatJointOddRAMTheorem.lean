module

public import Rubik.FlatJointOddPrefixRAM
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! The odd solver reads the middle sticker, emits the cross correction,
and appends the output of the nine-pass interior solver. -/

@[expose] public section

namespace Rubik.Flat.JointRouting.SolverRAM

open Cslib.WordRAM RAMGeometryExpr Filter
open Rubik.Flat.Odd.FourChoiceRAM
open scoped Topology

abbrev pivotReg : Fin R := 125
abbrev zeroReg : Fin R := 126

def pivotExpr : E := exprBase 7 + 1024

private theorem pivot_good : Good pivotExpr := by decide

def loadPivot : Code .standard R :=
  .seq (evalCode pivotExpr (atReg := 6) (by decide) (by decide))
    (.seq (.op (.load pivotReg 6)) (.op (.const zeroReg 0)))

private theorem loadPivot_exec {t m : ℕ} (ht : 0 < t) (q : Odd.State m)
    (x : Data R) (hr : Reads t m x) (hp : x.mem (oddPivot t m) = (q none none).toNat) :
    ∃ y, ExecWithin (wordWidth t m) loadPivot x y 66 ∧ Reads t m y ∧
      y.regs dest = x.regs dest ∧ y.mem = x.mem ∧ y.regs pivotReg = (q none none).toNat ∧ y.regs zeroReg = 0 := by
  have h₀ : pivotExpr.eval (params t m) = oddPivot t m := by simp [pivotExpr, Expr.eval, evalBase]
  obtain ⟨a, ha, ham, har, haf⟩ := eval_exec pivotExpr x (atReg := 6) le_rfl
    (by decide) (params t m) (fun i => hr i) (good_safe ht pivot_good)
  rw [h₀] at har
  let b := a.set pivotReg (q none none).toNat
  let c := b.set zeroReg 0
  have hb : ExecWithin (wordWidth t m) (.op (.load pivotReg 6) : Code .standard R) a b 1 := by
    change a.regs (6 : Fin R) = oddPivot t m at har
    simpa only [har, ham, hp, b] using
      (ExecWithin.load (B := .standard) (w := wordWidth t m) (x := a) (d := pivotReg) (a := 6))
  have hc : ExecWithin (wordWidth t m) (.op (.const zeroReg 0) : Code .standard R) b c 1 :=
    ExecWithin.const (fits_addr (Nat.zero_le _))
  have hdest := haf dest (.inr (by decide))
  refine ⟨c, (ha.seq (hb.seq hc)).mono (by decide), ?_, ?_, ham, ?_, Data.set_regs_self ..⟩
  · intro i
    have hk : (Fin.castLE (by decide) i : Fin R) ≠ pivotReg ∧
        (Fin.castLE (by decide) i : Fin R) ≠ zeroReg := by
      constructor
      · intro h
        have he : i.val = 125 := congrArg Fin.val h
        have := i.isLt
        omega
      · intro h
        have he : i.val = 126 := congrArg Fin.val h
        have := i.isLt
        omega
    rw [show c.regs (Fin.castLE (by decide) i) = a.regs (Fin.castLE (by decide) i) by
      simp [c, b, Data.set_regs_of_ne, hk.1, hk.2]]
    exact (haf _ (.inl i.isLt)).trans (hr i)
  · simpa +decide [c, b] using hdest
  · simp +decide [c, b]

def oddPrelude (b : Bool) : Code .standard R :=
  .seq (adjustCode b) (crossCode b crossScans)

def oddChoice : Code .standard R :=
  .branch (.eq pivotReg zeroReg) (oddPrelude false) (oddPrelude true)

def oddCode (t : ℕ) : Code .standard R :=
  .seq (startup t) (.seq (flagCode 7 false) (.seq loadPivot (.seq oddChoice coreCode)))

def oddTimeConstant (t : ℕ) : ℕ := coreTime t + 12000

private theorem oddChoice_exec {t m : ℕ} (ht : 0 < t) (hm : 0 < m) (q : Odd.State m)
    (x : Data R) (hr : Reads t m x) (hd : x.regs dest = out t m)
    (hp : x.regs pivotReg = (q none none).toNat) (hz : x.regs zeroReg = 0)
    (hc : OddColors t q x.mem) (hT : OddTable t m x.mem)
    (hf : ∀ i < m, x.mem (flags t m + i) = (Conjugated.parity (i / wFor t m)).toNat) :
    let pr := crossWord q (wFor t m)
    ∃ y, ExecWithin (wordWidth t m) oddChoice x y (8800 * (m + 1) ^ 2) ∧
      Reads t m y ∧ y.regs dest = out t m + pr.length ∧
      Block.HoldsList (out t m) (pr.map PrefixRAM.encodeMove) y.mem ∧
      (∀ i j : Fin m, y.mem (raw t m + i.val * m + j.val) =
        Ternary.RowFlagsRAM.encodeOrbit (Odd.jointInput q (wFor t m) i j)) ∧
      ∀ a < raw t m, y.mem a = x.mem a := by
  have hraw : raw t m + m * m ≤ planes t m := span_poly (by nlinarith)
  have hbase₄ := hraw.trans (base_mono t m (show 1 ≤ 4 by decide))
  have hbase₂ : raw t m + m * m ≤ flags t m := hraw.trans (base_mono t m (by decide))
  have hbase₉ : raw t m + m * m ≤ out t m := hraw.trans (base_mono t m (by decide))
  obtain ⟨a, ha, har, had, hav, haf⟩ := adjust_exec ht hm q x hr hc hT hf
  have hflags : ∀ i < m, a.mem (flags t m + i) = (Conjugated.parity (i / wFor t m)).toNat := by
    intro i hi
    rw [haf _ (.inr (hbase₂.trans (Nat.le_add_right ..))), hf i hi]
  have hroom : out t m + (crossScans.map (crossLen m)).sum ≤ limit t m := by
    have hh : out t m + (7 * m + 1) ≤ limit t m := span_poly (by nlinarith)
    simp only [crossScans, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, crossLen]
    omega
  obtain ⟨b, hb, hbr, hbd, hbw, hbf⟩ := cross_exec ht q crossScans a har
    (hc.congr fun i hi _ => haf i (.inr (hbase₄.trans hi))) hflags
    (out t m) (had.trans hd) le_rfl hroom
  have he : ExecWithin (wordWidth t m) (oddPrelude (q none none)) x b (8700 * (m + 1) ^ 2 + 1) := by
    refine (ha.seq hb).mono ?_
    change 1500 * (m + 1) ^ 2 + (8 * (900 * (m + 1) ^ 2) + 1) ≤ _
    omega
  have hbranch : ExecWithin (wordWidth t m) oddChoice x b (8700 * (m + 1) ^ 2 + 1 + 2) := by
    cases h : q none none
    · have hc' : (Cond.eq pivotReg zeroReg).Holds x := by simp [Cond.Holds, hp, hz, h]
      rw [h] at he
      exact (ExecWithin.branch_pos (neg := oddPrelude true) hc' he).mono (Nat.le_succ _)
    · have hc' : ¬(Cond.eq pivotReg zeroReg).Holds x := by simp [Cond.Holds, hp, hz, h]
      rw [h] at he
      exact ExecWithin.branch_neg hc' he
  refine ⟨b, hbranch.mono (by nlinarith), hbr, hbd, hbw, ?_, ?_⟩
  · intro i j
    have hi := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    have := j.isLt
    rw [hbf _ ((show raw t m + i.val * m + j.val < raw t m + m * m by omega).trans_le hbase₉), hav]
  · intro i hi
    rw [hbf _ (hi.trans_le ((Nat.le_add_right ..).trans hbase₉)), haf i (.inl hi)]

/-- The odd solver charges the cross scans, interior adjustment, geometry,
route lookup, and emission of the whole solution. -/
theorem run_odd {t m : ℕ} (p : Portfolio t) (ht : 0 < t)
    (hm : 0 < m) (hu : 0 < unitFor t m) (hwm : wFor t m ≤ m)
    (hb : m.log2 + 1 ≤ 2 * wFor t m)
    (scramble : List (Odd.Move m)) (x : Data R)
    (hd : x.regs inputDim = m)
    (hc : OddColors t (Odd.execute scramble (fun _ _ => false)) x.mem)
    (hO : OddTable t m x.mem) (hT : LookupRAM.Table t 0 p x.mem) :
    let q := Odd.execute scramble (fun _ _ => false)
    ∃ y word, ExecWithin (wordWidth t m) (oddCode t) x y (oddTimeConstant t * (2 * m + 1) ^ 2) ∧
      y.regs dest = out t m + word.length ∧
      Block.HoldsList (out t m) (word.map PrefixRAM.encodeMove) y.mem ∧
      Odd.execute word q = (fun _ _ => false) ∧
      word.length ≤ moveBudget m t (unitFor t m) + (7 * m + 1) := by
  let q := Odd.execute scramble (fun _ _ => false)
  let w := wFor t m
  let qi : Input m := fun i j => ⟨Odd.jointInput q w i j, Odd.jointInput_valid scramble w i j⟩
  let pr := crossWord q w
  have hw : 0 < wFor t m := by change 0 < blockRows t * unitFor t m; unfold blockRows; positivity
  obtain ⟨a, ha, har, had, haf⟩ := startup_exec ht x hd
  obtain ⟨b, hflags, hbr, hbd, hbv, hbf⟩ := flag_exec 7 false ht hwm a har
  have hv (i : ℕ) (hi : i < m) : b.mem (flags t m + i) = (Conjugated.parity (i / w)).toNat := by
    have he := hbv i hi
    change b.mem (flags t m + i) = (Emit.afterFlag w 7 i false).toNat at he
    simpa only [joint_afterFlag] using he
  have hbelow : flags t m + m ≤ oddRaw t m := (flags_end t m).trans (base_mono t m (by decide))
  have hcb : OddColors t q b.mem :=
    hc.congr fun i hi _ => (hbf i (.inr (hbelow.trans hi))).trans (congrFun haf i)
  obtain ⟨c, hload, hcr, hcd, hcf, hcp, hcz⟩ := loadPivot_exec ht q b hbr hcb.pivot
  have hOld : OddTable t m c.mem := by
    intro i hi
    rw [hcf, hbf _ (.inr (hbelow.trans ((base_mono t m (by decide : 4 ≤ 7)).trans (Nat.le_add_right ..)))), haf]
    exact hO i hi
  obtain ⟨d, hchoice, hdr, hdd, hdw, hdv, hdf⟩ := oddChoice_exec ht hm q c hcr
    (hcd.trans (hbd.trans had)) hcp hcz (hcf ▸ hcb) hOld (hcf ▸ hv)
  have hdTable : LookupRAM.Table t 0 p d.mem := by
    intro i hi
    have hil : 0 + i < raw t m := by simpa [base] using hi
    have hb₀ := base_mono t m (show 0 ≤ 2 by decide)
    rw [hdf _ hil, hcf, hbf _ (.inl (hil.trans_le hb₀)), haf]
    exact hT i hi
  have hpr : pr.length ≤ 7 * m + 1 := crossWord_length q w
  obtain ⟨y, hy, hyo, hyw, hyf⟩ := core_exec p ht hm hw hwm hb qi d hdr
    (out t m + pr.length) hdd (Nat.le_add_right ..) (Nat.add_le_add_left hpr _) hdv hdTable
  let routes := codes p ht (unitFor t m) qi
  let body := Emit.route hm hw routes
  have hprefix : Block.HoldsList (out t m) (pr.map PrefixRAM.encodeMove) y.mem :=
    hdw.frame (fun i hi hj => hyf i hi (by simpa only [List.length_map] using hj))
  have hbody : Block.HoldsList (out t m + pr.length) ((body.map Odd.liftMove).map PrefixRAM.encodeMove) y.mem := by
    simpa only [List.map_map, Function.comp_def, PrefixRAM.encode_lift] using hyw
  refine ⟨y, pr ++ body.map Odd.liftMove, ?_, ?_, ?_, ?_, ?_⟩
  · have hF : setupTime (by decide) none flagArgs ≤ 65 * 37 + 1 :=
      setupTime_le (by decide) none flagArgs (Good.sized flag_good)
    have hC : recordCost [AfterRAM.expr (7 : JointCover.Pass).val false] + 3 ≤ 64 := by decide
    have hf : setupTime (by decide) none flagArgs +
        ((recordCost [AfterRAM.expr (7 : JointCover.Pass).val false] + 3) * m + 2) ≤ 2500 * (m + 1) ^ 2 := by
      have := Nat.mul_le_mul_right m hC
      nlinarith
    have ht' : 160 * (m + 1) ^ 2 + (2500 * (m + 1) ^ 2 +
        (66 + (8800 * (m + 1) ^ 2 + coreTime t * (m + 1) ^ 2))) ≤
        oddTimeConstant t * (m + 1) ^ 2 := by
      unfold oddTimeConstant
      rw [Nat.add_mul]
      nlinarith
    exact (ha.seq ((hflags.mono hf).seq (hload.seq (hchoice.seq hy)))).mono
      (ht'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  · simpa only [List.length_append, List.length_map, Nat.add_assoc] using hyo
  · rw [List.map_append, Block.holdsList_append_iff, List.length_map]
    exact ⟨hprefix, hbody⟩
  · rw [Odd.execute_append, crossWord_effect, Odd.execute_emit_lift]
    simpa only [Odd.jointLift, Odd.execute_append] using
      Odd.execute_jointLift q w routes (solve_correct p ht (unitFor t m) qi)
  · simpa only [List.length_append, List.length_map, Nat.add_comm] using
      Nat.add_le_add hpr (Emit.route_length p ht hu hm qi)

theorem odd_wordRAM (ε : ℝ) (hε : 0 < ε) :
    ∃ (t : ℕ) (p : Portfolio t), ∀ᶠ m : ℕ in atTop,
      ∀ (scramble : List (Odd.Move m)) (x : Data R),
      let q := Odd.execute scramble (fun _ _ => false)
      x.regs inputDim = m → OddColors t q x.mem → OddTable t m x.mem → LookupRAM.Table t 0 p x.mem →
      ∃ y word, ExecWithin (wordWidth t m) (oddCode t) x y (oddTimeConstant t * (2 * m + 1) ^ 2) ∧
        y.regs dest = out t m + word.length ∧
        Block.HoldsList (out t m) (word.map PrefixRAM.encodeMove) y.mem ∧
        Odd.execute word q = (fun _ _ => false) ∧
        (word.length : ℝ) ≤ (coefficient + ε) * (2 * (m : ℝ) + 1) ^ 2 / lg (2 * (m : ℝ) + 1) := by
  obtain ⟨t, ht, ⟨p⟩⟩ := exists_portfolio
  let c : ℝ := coefficient + ε / 2
  have hc : 0 < c := by unfold c coefficient; positivity
  let δ := (ε / 2) / c
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨t, p, ?_⟩
  filter_upwards [width_eventually ht, budget_eventually ht (ε / 2) (by positivity), Odd.shift_side δ hδ,
    eventually_ge_atTop (1 : ℕ)] with m hwidth hbudget hshift hm
  intro scramble x q hd hraw ho ht'
  obtain ⟨y, word, hr, hn, hwords, hs, hl⟩ := run_odd p ht (by omega : 0 < m) hwidth.1 hwidth.2.1
    hwidth.2.2 scramble x hd hraw ho ht'
  refine ⟨y, word, hr, hn, hwords, hs, ?_⟩
  have hl' : (word.length : ℝ) ≤ (moveBudget m t (unitFor t m) : ℝ) + (7 * (m : ℝ) + 1) := by
    exact_mod_cast hl
  let n := 2 * (m : ℝ)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfactor : c * (1 + δ) = coefficient + ε := by unfold δ; field_simp; unfold c; ring
  calc
    _ ≤ (moveBudget m t (unitFor t m) : ℝ) + 8 * (m : ℝ) := by linarith only [hl', hm']
    _ ≤ c * n ^ 2 / lg n := hbudget
    _ ≤ c * ((1 + δ) * (n + 1) ^ 2 / lg (n + 1)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hshift hc.le
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, hfactor]

end Rubik.Flat.JointRouting.SolverRAM
