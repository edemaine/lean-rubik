module

public import Rubik.FlatJointMachine
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! The even-board solver starts with the dimension, encoded colors, and
the fixed block table. It computes its strip width and all geometry. -/

@[expose] public section

namespace Rubik.Flat.JointRouting.SolverRAM

open Cslib.WordRAM Cslib.Algorithms.WordRAM
open Cube.Slotnet61 RAMGeometryExpr
open Rubik.Flat.Ternary.GroupedRAM (encodeMove)
open Filter
open scoped Topology

abbrev inputDim : Fin R := 0
abbrev unitReg : Fin R := 1
abbrev logReg : Fin R := 2
abbrev fixedReg : Fin R := 3
abbrev blockReg : Fin R := 4
abbrev radixReg : Fin R := 5

def widthBank (i : Fin 5) : Fin R := ⟨20 + i.val, by change _ < 256; have := i.isLt; omega⟩
def logBank (i : Fin 4) : Fin R := ⟨30 + i.val, by change _ < 256; have := i.isLt; omega⟩
private theorem widthBank_inj : Function.Injective widthBank :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private theorem logBank_inj : Function.Injective logBank :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

abbrev wa := widthBank WidthRAM.arg
abbrev wo := widthBank WidthRAM.output
abbrev la := logBank NatLog.arg
abbrev lo := logBank NatLog.result
abbrev lOne := logBank NatLog.one

def initArgs : Code .standard R := ram[wa ← inputDim; la ← inputDim]
def setParams (t : ℕ) : Code .standard R := ram[
  unitReg ← wo;
  logReg ← lo + lOne;
  fixedReg ← #(Lookup.tableEnd t);
  blockReg ← #(blockRows t);
  radixReg ← #(16 ^ blockRows t) ]

def startOutput : Code .standard R := .seq
  (evalCode (exprBase 9) (atReg := 6) (by decide) (by decide)) (.op (.copy dest 6))

def startup (t : ℕ) : Code .standard R :=
  .seq initArgs (.seq ((WidthRAM.codeFor (blockBits t)).rename widthBank)
    (.seq (NatLog.program.rename logBank) (.seq (setParams t) startOutput)))

theorem startup_exec {t m : ℕ} (ht : 0 < t) (x : Data R) (hd : x.regs inputDim = m) :
    ∃ y, ExecWithin (wordWidth t m) (startup t) x y (160 * (m + 1) ^ 2) ∧
      Reads t m y ∧ y.regs dest = out t m ∧ y.mem = x.mem := by
  have hL := Nat.log2_le_self m
  have hM : 2 * (m + 2) ≤ limit t m := by unfold limit base pitch; nlinarith
  have hB : blockBits t ≤ limit t m := by
    have he := params_bound (m := m) ht (4 : Fin 6)
    change blockRows t ≤ _ at he
    unfold blockRows blockBits at *
    omega
  have hF (n : ℕ) (h : n ≤ 2 * (m + 2)) : Fits (wordWidth t m) n := fits_addr (h.trans hM)
  let a := x.set wa m |>.set la m
  have ha : ExecWithin (wordWidth t m) initArgs x a 2 := by
    unfold initArgs
    ram_eval [a, hd, show inputDim ≠ wa by decide]
  obtain ⟨b, hb, ⟨hbunit, hbmem⟩, hbkeep⟩ := ExecWithin.rename_post widthBank_inj
    (WidthRAM.execFor (block := blockBits t) (a.comap widthBank)
      (by simp +decide [a, Data.comap_regs]) (fits_addr (max_le hB hM)))
  have hba : b.regs la = m := by
    rw [hbkeep _ (fun j hj => by
      have h : 20 + j.val = la.val := congrArg Fin.val hj
      change _ = 30 at h
      have := j.isLt
      omega)]
    exact Data.set_regs_self ..
  obtain ⟨c, hc, ⟨hcl, hcm, hc1, _⟩, hcf⟩ := ExecWithin.rename_post logBank_inj
    (NatLog.exec (b.comap logBank) (hF 2 (by omega)) (by rw [Data.comap_regs, hba]; exact hF _ (by omega))
      (by rw [Data.comap_regs, hba, ← Nat.log2_eq_log_two]; exact hF _ (by omega)))
  change c.regs lo = Nat.log 2 (b.regs la) at hcl
  change ExecWithin (wordWidth t m) (NatLog.program.rename logBank) b c
    (4 * Nat.log 2 (b.regs la) + 5) at hc
  rw [hba, ← Nat.log2_eq_log_two] at hc hcl
  have hcu : c.regs wo = unitFor t m := by
    rw [hcf _ (fun j hj => by
      have h : 30 + j.val = wo.val := congrArg Fin.val hj
      have hs : wo.val < 30 := by decide
      omega)]
    exact hbunit
  have hcD : c.regs inputDim = m := by
    rw [hcf _ (fun j hj => by have h : 30 + j.val = 0 := congrArg Fin.val hj; omega),
      hbkeep _ (fun j hj => by have h : 20 + j.val = 0 := congrArg Fin.val hj; omega)]
    simpa +decide [a] using hd
  let z := c.set unitReg (unitFor t m) |>.set logReg (m.log2 + 1)
    |>.set fixedReg (Lookup.tableEnd t) |>.set blockReg (blockRows t)
    |>.set radixReg (16 ^ blockRows t)
  have hz : ExecWithin (wordWidth t m) (setParams t) c z 5 := by
    change c.regs lOne = 1 at hc1
    have hf : Fits (wordWidth t m) (m.log2 + 1) := hF _ (by omega)
    have hf₃ := fits_addr (params_bound (m := m) ht (3 : Fin 6))
    have hf₄ := fits_addr (params_bound (m := m) ht (4 : Fin 6))
    have hf₅ := fits_addr (params_bound (m := m) ht (5 : Fin 6))
    change Fits (wordWidth t m) (Lookup.tableEnd t) at hf₃
    change Fits (wordWidth t m) (blockRows t) at hf₄
    change Fits (wordWidth t m) (16 ^ blockRows t) at hf₅
    unfold setParams
    ram_eval [z, hcu, hcl, hc1, hf, hf₃, hf₄, hf₅]
  have hReads : Reads t m z := by
    intro i
    fin_cases i
    · change z.regs inputDim = m
      simp +decide [z, hcD]
    · change z.regs unitReg = unitFor t m
      simp +decide [z]
    · change z.regs logReg = m.log2 + 1
      simp +decide [z]
    · change z.regs fixedReg = Lookup.tableEnd t
      simp +decide [z]
    · change z.regs blockReg = blockRows t
      simp +decide [z]
    · change z.regs radixReg = 16 ^ blockRows t
      simp +decide [z]
  obtain ⟨v, hv, hvm, hvout, hvkeep⟩ := eval_exec (exprBase 9) z (atReg := 6) le_rfl
    (by decide) (params t m) (fun i => hReads i) (good_safe ht (by decide))
  have hstart : ∃ y, ExecWithin (wordWidth t m) startOutput z y ((exprBase 9).size + 1) ∧
      y.regs dest = out t m ∧ Reads t m y ∧ y.mem = z.mem := by
    let y := v.set dest (out t m)
    have hh : ExecWithin (wordWidth t m) (.op (.copy dest 6) : Code .standard R) v y 1 := by
      rw [evalBase] at hvout
      change v.regs (6 : Fin R) = out t m at hvout
      simpa only [hvout, y] using
        (ExecWithin.copy (B := .standard) (w := wordWidth t m) (x := v) (d := dest) (s := 6))
    refine ⟨y, hv.seq hh, Data.set_regs_self .., ?_, hvm⟩
    intro i
    exact (Data.set_regs_of_ne (by
      intro he
      have hh : i.val = 255 := congrArg Fin.val he
      have := i.isLt
      omega) _).trans ((hvkeep _ (.inl i.isLt)).trans (hReads i))
  obtain ⟨y, hy, hyd, hyr, hym⟩ := hstart
  have hlog' : (m.log2 + 1).log2 ≤ m + 1 :=
    (Nat.log2_le_self _).trans (by omega)
  have hsz : (exprBase 9).size ≤ 64 := by decide
  refine ⟨y, (ha.seq (hb.seq (hc.seq (hz.seq hy)))).mono ?_, hyr, hyd, ?_⟩
  · nlinarith
  · exact hym.trans (hcm.trans hbmem)


def coreCode : Code .standard R :=
  .seq paddingCode (.seq geometryCode (bodyCode (List.finRange 21)))

def evenCode (t : ℕ) : Code .standard R := .seq (startup t) coreCode

def coreTime (t : ℕ) : ℕ :=
  (5 * blockRows t + 400) +
    (RAMRegisterInit.cost (setupTasks (by decide : 74 ≤ 127) none geometryArgs) +
      (recordCost FourChoice.StageGeometryRAM.expressions + 3) + 2) +
    21 * (18 * blockRows t + 20000) + 1

def timeConstant (t : ℕ) : ℕ := 160 + coreTime t

/-- Run the twenty-one passes on the prepared interior, appending to existing moves. -/
theorem core_exec {t m : ℕ} (p : Portfolio t) (ht : 0 < t)
    (hm : 0 < m) (hw : 0 < wFor t m) (hw' : wFor t m ≤ m)
    (hb : m.log2 + 1 ≤ 2 * wFor t m) (q : Input m) (x : Data R)
    (hr : Reads t m x) (n : ℕ) (hn : x.regs dest = n)
    (hlo : out t m ≤ n) (hhi : n ≤ out t m + (7 * m + 1))
    (hc : Colors t q x.mem) (hT : LookupRAM.Table t 0 p x.mem) :
    let word := Emit.route hm hw (codes p ht (unitFor t m) q)
    ∃ y, ExecWithin (wordWidth t m) coreCode x y (coreTime t * (m + 1) ^ 2) ∧
      y.regs dest = n + word.length ∧ Block.HoldsList n (word.map encodeMove) y.mem ∧
      ∀ i, out t m ≤ i → i < n → y.mem i = x.mem i := by
  obtain ⟨b, hpad, hbr, hbd, hbi, hbf⟩ := padding_exec ht q x hr hc
  obtain ⟨c, hgeo, hcr, hcd, hch, hcf⟩ := geometry_exec ht hw hw' b hbr
  have hI : Image p q c.mem := by
    refine ⟨?_, ?_, hch⟩
    · intro i hi j
      have hrow := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at hrow
      have ht := padded_below t m
      have h' := base_mono t m (show 1 ≤ 3 by decide)
      have := j.isLt
      change planes t m ≤ desc t m at h'
      rw [hcf _ (.inl (by omega))]
      exact hbi i hi j
    · intro i hi
      have hh : 0 + i < raw t m := by unfold raw base; omega
      rw [hcf _ (.inl (hh.trans_le (base_mono t m (by decide)))),
        hbf _ (.inl (by omega))]
      exact hT i hi
  have hroom : n + (List.finRange 21).length * phaseRoom m ≤ limit t m := by
    rw [List.length_finRange]
    have hh := span_poly (t := t) (m := m) (s := 9)
      (a := 7 * m + 1 + 21 * phaseRoom m) (by unfold phaseRoom; nlinarith)
    change out t m + (7 * m + 1 + 21 * phaseRoom m) ≤ limit t m at hh
    omega
  obtain ⟨y, hy, _, hyd, hyw, hyf⟩ := body_exec p ht q hm hw hw' hb (List.finRange 21)
    c hcr n (hcd.trans (hbd.trans hn)) hlo hroom hI
  have he : (List.finRange 21).flatMap (fun k => Emit.phase hm hw k.val (codes p ht (unitFor t m) q)) =
      Emit.route hm hw (codes p ht (unitFor t m) q) := by
    unfold Emit.route
    have hf : (List.finRange 21).map Fin.val = List.range 21 := by
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp
    rw [← hf, List.flatMap_map]
  rw [he] at hyd hyw
  refine ⟨y, (hpad.seq (hgeo.seq hy)).mono ?_, hyd, hyw, ?_⟩
  · simp only [List.length_finRange]
    let S := (m + 1) ^ 2
    have hS : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
    have hmS : m + 2 ≤ S := by unfold S; nlinarith
    let G := setupTime (by decide : 74 ≤ 127) none geometryArgs
    let C := recordCost FourChoice.StageGeometryRAM.expressions + 3
    have hg : G + C * (m + 2) + 2 ≤ (G + C + 2) * S := by
      have hG : G ≤ G * S := Nat.le_mul_of_pos_right _ (by omega)
      have hC := Nat.mul_le_mul_left C hmS
      have h2 : 2 ≤ 2 * S := Nat.le_mul_of_pos_right _ (by omega)
      simpa only [Nat.add_mul] using Nat.add_le_add (Nat.add_le_add hG hC) h2
    change (5 * blockRows t + 400) * S +
      (G + C * (m + 2) + 2 + (21 * ((18 * blockRows t + 20000) * S) + 1)) ≤
      coreTime t * S
    calc
      _ ≤ (5 * blockRows t + 400) * S +
          ((G + C + 2) * S + (21 * ((18 * blockRows t + 20000) * S) + S)) :=
        Nat.add_le_add_left (Nat.add_le_add hg (Nat.add_le_add_left hS _)) _
      _ = _ := by
        change _ = ((5 * blockRows t + 400) + (G + C + 2) + 21 * (18 * blockRows t + 20000) + 1) * S
        ring
  · intro i hi hin
    have hbelow : base t m 4 ≤ i := (base_mono t m (show 4 ≤ 9 by decide)).trans hi
    refine (hyf i (.inr (.inr ⟨hi, hin⟩))).trans ((hcf i (.inr hbelow)).trans (hbf i (.inr ?_)))
    exact (base_mono t m (by decide : 1 ≤ 4)).trans hbelow

/-- The even solver starts with encoded colors and the fixed lookup table.
It computes the strip width and all descriptors before selecting moves. -/
theorem run_even {t m : ℕ} (p : Portfolio t) (ht : 0 < t)
    (hm : 0 < m) (hu : 0 < unitFor t m) (hw' : wFor t m ≤ m)
    (hb : m.log2 + 1 ≤ 2 * wFor t m)
    (q : Input m) (x : Data R) (hd : x.regs inputDim = m)
    (hc : Colors t q x.mem) (hT : LookupRAM.Table t 0 p x.mem) :
    ∃ y word, ExecWithin (wordWidth t m) (evenCode t) x y (timeConstant t * (2 * m) ^ 2) ∧
      y.regs dest = out t m + word.length ∧
      Block.HoldsList (out t m) (word.map encodeMove) y.mem ∧
      execute word (board q) = (fun _ _ => solved) ∧ word.length ≤ moveBudget m t (unitFor t m) := by
  have hw : 0 < wFor t m := by change 0 < blockRows t * unitFor t m; unfold blockRows; positivity
  obtain ⟨a, ha, har, had, ham⟩ := startup_exec ht x hd
  obtain ⟨y, hy, hyDest, hyWords, _⟩ := core_exec p ht hm hw hw' hb q a har
    (out t m) had le_rfl (Nat.le_add_right ..) (ham ▸ hc) (ham ▸ hT)
  refine ⟨y, _, (ha.seq hy).mono ?_, hyDest, hyWords, ?_, Emit.route_length p ht hu hm q⟩
  · rw [← Nat.add_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · rw [Emit.execute_route]
    exact solve_correct p ht _ q

/-- The same word-RAM program meets the asymptotic move bound and a
quadratic instruction bound on every sufficiently large even board. -/
theorem even_wordRAM (ε : ℝ) (hε : 0 < ε) :
    ∃ (t : ℕ) (p : Portfolio t), ∀ᶠ m : ℕ in atTop, ∀ (scramble : Sparse.Word m) (x : Data R),
      let color := execute scramble (fun _ _ => solved)
      let q : Input m := fun i j => ⟨color i j, execute_valid scramble _ (fun _ _ => rfl) i j⟩
      x.regs inputDim = m → Colors t q x.mem → LookupRAM.Table t 0 p x.mem →
      ∃ y word, ExecWithin (wordWidth t m) (evenCode t) x y (timeConstant t * (2 * m) ^ 2) ∧
        y.regs dest = out t m + word.length ∧ Block.HoldsList (out t m) (word.map encodeMove) y.mem ∧
        execute word color = (fun _ _ => solved) ∧
        (word.length : ℝ) ≤ (coefficient + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  obtain ⟨t, ht, ⟨p⟩⟩ := exists_portfolio
  refine ⟨t, p, ?_⟩
  filter_upwards [width_eventually ht, budget_eventually ht ε hε, eventually_ge_atTop (1 : ℕ)]
    with m hw hbudget hm
  intro scramble x color q hd hc hT
  obtain ⟨y, word, hy, hyout, hywords, hsolves, hlen⟩ := run_even p ht (by omega : 0 < m)
    hw.1 hw.2.1 hw.2.2 q x hd hc hT
  exact ⟨y, word, hy, hyout, hywords, hsolves,
    (by exact_mod_cast hlen : (word.length : ℝ) ≤ moveBudget m t (unitFor t m)).trans
      ((le_add_of_nonneg_right (by positivity)).trans hbudget)⟩

end Rubik.Flat.JointRouting.SolverRAM
