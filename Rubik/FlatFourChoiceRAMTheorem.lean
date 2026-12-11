module

public import Rubik.FlatFourChoiceStartupReady
public import Rubik.Slotnet61WidthRAM
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! End-to-end native programs for flat boards. The input is the encoded
orbit coloring and, on odd boards, the central-cross bits. The programs
compute their own strip width and dimension-dependent tables. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RAMLayout

open Cslib.WordRAM Cslib.Algorithms.WordRAM Cube.Slotnet61 Geometry
open Sparse (Word)
open Filter
open scoped Topology

attribute [local irreducible] fixedEnd routeTable BlockTable.blockSize

abbrev dimReg : Fin CoreSize := 0
abbrev unitReg : Fin CoreSize := 1
abbrev logReg : Fin CoreSize := 2
abbrev pivotReg : Fin CoreSize := 3
abbrev fixedReg : Fin CoreSize := 4
abbrev tableReg : Fin CoreSize := 5

def widthBank (r : Fin 5) : Fin CoreSize := ⟨8 + r.val, by change 8 + r.val < 40 * 512 + 1; have := r.isLt; omega⟩
def logBank (r : Fin 4) : Fin CoreSize := ⟨16 + r.val, by change 16 + r.val < 40 * 512 + 1; have := r.isLt; omega⟩

private theorem widthBank_inj : Function.Injective widthBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem logBank_inj : Function.Injective logBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

abbrev warg := widthBank WidthRAM.arg
abbrev wout := widthBank WidthRAM.output
abbrev larg := logBank NatLog.arg
abbrev lout := logBank NatLog.result
abbrev lone := logBank NatLog.one

def copySize : Code .standard CoreSize := ram[warg ← dimReg; larg ← dimReg]

def copyWith (F R : ℕ) : Code .standard CoreSize :=
  ram[unitReg ← wout; logReg ← lout + lone; fixedReg ← #F; tableReg ← #R]

abbrev copyParameters := copyWith fixedEnd routeTable

private theorem copy_with_exec {W u l F R : ℕ} (d : Data CoreSize)
    (hu : d.regs wout = u) (hl : d.regs lout = l) (ho : d.regs lone = 1)
    (hf : Fits W F) (hr : Fits W R) (hlog : Fits W (l + 1)) :
    ExecWithin W (copyWith F R) d
      ((((d.set unitReg u).set logReg (l + 1)).set fixedReg F).set tableReg R) 4 := by
  unfold copyWith
  ram_eval [hu, hl, ho, hf, hr, hlog]

def logCode : Code .standard CoreSize :=
  .seq copySize (.seq ((WidthRAM.codeFor 100000).rename widthBank) (NatLog.program.rename logBank))

def parameters : Code .standard CoreSize := .seq logCode copyParameters

private theorem registers6 {r : ℕ} (x : Data r) (h : 6 ≤ r) (v : Fin 6 → ℕ)
    (h0 : x.regs (Fin.castLE h 0) = v 0) (h1 : x.regs (Fin.castLE h 1) = v 1)
    (h2 : x.regs (Fin.castLE h 2) = v 2) (h3 : x.regs (Fin.castLE h 3) = v 3)
    (h4 : x.regs (Fin.castLE h 4) = v 4) (h5 : x.regs (Fin.castLE h 5) = v 5) :
    ∀ i, x.regs (Fin.castLE h i) = v i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private theorem log_exec {W m c : ℕ} (x : Data CoreSize)
    (hd : x.regs dimReg = m) (hc : x.regs pivotReg = c) (hfit : Fits W (max 100000 (2 * (m + 2)))) :
    ∃ y, ExecWithin W logCode x y (8 * m.log2 + 4 * (m.log2 + 1).log2 + 27) ∧
      y.mem = x.mem ∧ y.regs dimReg = m ∧ y.regs pivotReg = c ∧
      y.regs wout = unitFor m ∧ y.regs lout = m.log2 ∧ y.regs lone = 1 := by
  have hl : m.log2 ≤ m := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self ..
  have hsmall (v : ℕ) (hv : v ≤ 2 * (m + 2)) : Fits W v :=
    hfit.of_le (hv.trans (le_max_right ..))
  let a := (x.set warg m).set larg m
  have ha : ExecWithin W copySize x a 2 := by
    unfold copySize
    ram_eval [a, hd, show dimReg ≠ warg by decide]
  have har : (a.comap widthBank).regs WidthRAM.arg = m := by
    change a.regs warg = m
    simp only [a, Data.set_regs_of_ne (by decide : warg ≠ larg), Data.set_regs_self]
  obtain ⟨b, hb, ⟨hbu, hbm⟩, hbf⟩ := ExecWithin.rename_post (x := a) widthBank_inj
    (WidthRAM.execFor (block := 100000) (a.comap widthBank) har hfit)
  have hbKeep (i : Fin CoreSize) (hi : i.val < 8 ∨ 13 ≤ i.val) : b.regs i = a.regs i :=
    hbf i (fun j hj => by
      have he : 8 + j.val = i.val := congrArg Fin.val hj
      have := j.isLt
      omega)
  have hbr : (b.comap logBank).regs NatLog.arg = m := by
    change b.regs larg = m
    rw [hbKeep _ (.inr (by decide))]
    exact Data.set_regs_self ..
  obtain ⟨d, hdo, ⟨hdl, hdm, hd1, _⟩, hdf⟩ := ExecWithin.rename_post (x := b) logBank_inj
    (NatLog.exec (b.comap logBank) (hsmall 2 (by omega)) (by rw [hbr]; exact hsmall _ (by omega))
      (by rw [hbr, ← Nat.log2_eq_log_two]; exact hsmall _ (by omega)))
  rw [hbr, ← Nat.log2_eq_log_two] at hdo hdl
  have hdKeep (i : Fin CoreSize) (hi : i.val < 16) : d.regs i = b.regs i :=
    hdf i (fun j hj => by have he : 16 + j.val = i.val := congrArg Fin.val hj; omega)
  have hunit : d.regs wout = unitFor m := (hdKeep _ (by decide)).trans hbu
  have hdlog : d.regs lout = m.log2 := hdl
  have hdone : d.regs lone = 1 := hd1
  have hd0 := (hdKeep dimReg (by decide)).trans ((hbKeep dimReg (.inl (by decide))).trans
    (show a.regs dimReg = x.regs dimReg by
      simp only [a, Data.set_regs_of_ne (by decide : dimReg ≠ larg),
        Data.set_regs_of_ne (by decide : dimReg ≠ warg)]))
  have hd3 := (hdKeep pivotReg (by decide)).trans ((hbKeep pivotReg (.inl (by decide))).trans
    (show a.regs pivotReg = x.regs pivotReg by
      simp only [a, Data.set_regs_of_ne (by decide : pivotReg ≠ larg),
        Data.set_regs_of_ne (by decide : pivotReg ≠ warg)]))
  exact ⟨d, (ha.seq (hb.seq hdo)).mono (by omega), hdm.trans hbm,
    hd0.trans hd, hd3.trans hc, hunit, hdlog, hdone⟩

theorem parameters_exec {m c : ℕ} (x : Data CoreSize) (hm : 0 < m)
    (hd : x.regs dimReg = m) (hc : x.regs pivotReg = c) :
    ∃ y, ExecWithin (wordWidth m) parameters x y (50 * (m + 1) ^ 2) ∧
      y.mem = x.mem ∧ ∀ i : Fin 6, y.regs (Fin.castLE (by decide) i) = Startup.inputs m c i := by
  have hF : fixedEnd ≤ limit m := by unfold limit base; omega
  have hR : routeTable ≤ fixedEnd := by unfold fixedEnd; exact Nat.le_add_right ..
  have hl : m.log2 ≤ m := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self ..
  have hk : (m.log2 + 1).log2 ≤ m + 1 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_le_self 2 (m.log2 + 1)).trans (Nat.add_le_add_right hl _)
  have hmax : max 100000 (2 * (m + 2)) ≤ limit m := by
    have hp : 2 * (m + 2) ≤ pitch m := poly_span m _ (by nlinarith)
    have hfit := within (m := m) (s := 0) (by decide) hp
    exact max_le ((show 100000 ≤ m + 159871 by omega).trans (dimensions_le_limit m))
      ((Nat.le_add_left ..).trans hfit)
  have hsmall (v : ℕ) (hv : v ≤ 2 * (m + 2)) : Fits (wordWidth m) v :=
    addr_fits hm (hv.trans ((le_max_right _ _).trans hmax))
  obtain ⟨d, hrun, hmem, hd0, hd3, hunit, hdlog, hdone⟩ := log_exec x hd hc (addr_fits hm hmax)
  have hlogFit := hsmall (m.log2 + 1) (by omega)
  have hfixed := addr_fits hm hF
  have hroute := addr_fits hm (hR.trans hF)
  let y := (((d.set unitReg (unitFor m)).set logReg (m.log2 + 1)).set fixedReg fixedEnd).set tableReg routeTable
  have hy : ExecWithin (wordWidth m) copyParameters d y 4 :=
    copy_with_exec d hunit hdlog hdone hfixed hroute hlogFit
  have hs : m ≤ (m + 1) ^ 2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have hs' : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hcost : (8 * m.log2 + 4 * (m.log2 + 1).log2 + 27) + 4 ≤ 50 * (m + 1) ^ 2 := by omega
  refine ⟨y, (hrun.seq hy).mono hcost, hmem, ?_⟩
  have hdim : y.regs dimReg = m := by
    simp only [y, Data.set_regs_of_ne (by decide : dimReg ≠ tableReg),
      Data.set_regs_of_ne (by decide : dimReg ≠ fixedReg),
      Data.set_regs_of_ne (by decide : dimReg ≠ logReg),
      Data.set_regs_of_ne (by decide : dimReg ≠ unitReg), hd0]
  have hwidth : y.regs unitReg = unitFor m := by
    simp only [y, Data.set_regs_of_ne (by decide : unitReg ≠ tableReg),
      Data.set_regs_of_ne (by decide : unitReg ≠ fixedReg),
      Data.set_regs_of_ne (by decide : unitReg ≠ logReg), Data.set_regs_self]
  have hlog : y.regs logReg = m.log2 + 1 := by
    simp only [y, Data.set_regs_of_ne (by decide : logReg ≠ tableReg),
      Data.set_regs_of_ne (by decide : logReg ≠ fixedReg), Data.set_regs_self]
  have hcen : y.regs pivotReg = c := by
    simp only [y, Data.set_regs_of_ne (by decide : pivotReg ≠ tableReg),
      Data.set_regs_of_ne (by decide : pivotReg ≠ fixedReg),
      Data.set_regs_of_ne (by decide : pivotReg ≠ logReg),
      Data.set_regs_of_ne (by decide : pivotReg ≠ unitReg), hd3]
  have hfix : y.regs fixedReg = fixedEnd := by
    simp only [y, Data.set_regs_of_ne (by decide : fixedReg ≠ tableReg), Data.set_regs_self]
  have htab : y.regs tableReg = routeTable := Data.set_regs_self ..
  exact registers6 y (by decide) _ hdim hwidth hlog hcen hfix htab


def prepare (b : Bool) : Code .standard CoreSize := .seq parameters (Startup.regCode b)

def ProgramEven : Code .standard CoreSize := .seq (prepare false) evenCode
def ProgramOdd : Code .standard CoreSize := .seq (prepare true) oddCode

def timeConstant : ℕ := 50 + max (Startup.regCost false) (Startup.regCost true) + RuntimeConstant

private theorem charge_prepare (m : ℕ) (b : Bool) :
    (50 * (m + 1) ^ 2 + Startup.regCost b) + RuntimeConstant * (m + 1) ^ 2 ≤
      timeConstant * (m + 1) ^ 2 := by
  have hs : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hc : Startup.regCost b ≤ max (Startup.regCost false) (Startup.regCost true) := by
    cases b
    · exact le_max_left ..
    · exact le_max_right ..
  have he := hc.trans (Nat.le_mul_of_pos_right _ hs)
  unfold timeConstant
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add_right (Nat.add_le_add_left he _) _

/-- Execute the even-board solver with only the dimension, the encoded
board, and the fixed lookup tables supplied. -/
theorem run_even {m : ℕ} (q : Board (Fin m) (Fin m)) (x : Data CoreSize)
    (hu : 64 ≤ unitFor m) (hw : wide (unitFor m) ≤ m) (hb : m.log2 + 1 ≤ 2 * dense (unitFor m))
    (hd : x.regs dimReg = m) (hp : x.regs pivotReg = 0)
    (hf : FixedTables x.mem) (hraw : EvenColors q x.mem) (hv : ∀ i j, valid (q i j) = true) :
    ∃ y word, ExecWithin (wordWidth m) ProgramEven x y (timeConstant * (2 * m) ^ 2) ∧
      y.regs (evenBank (EvenRAM.emitBank EmitRAM.dest)) = base m 33 + word.length ∧
      Block.HoldsList (base m 33) (word.map GroupedRAM.encodeMove) y.mem ∧
      execute word q = (fun _ _ => solved) ∧ (word.length : ℝ) ≤ budget m (unitFor m) := by
  have hm := (EmitRAM.wide_pos (by omega : 0 < unitFor m)).trans_le hw
  obtain ⟨a, ha, ham, har⟩ := parameters_exec x hm hd hp
  obtain ⟨b, hb', hbm, hbr⟩ := Startup.reg_exec false a hm (by decide) har
  have hmem : b.mem = x.mem := hbm.trans ham
  obtain ⟨hc, he, ho⟩ := Startup.even_loaded hbr
  obtain ⟨y, w, hy, hyo, hyw, hys, hyl⟩ := even_exec q b hu hw hb (Startup.geometry_loaded hbr)
    (Startup.tail_loaded hbr) hc he ho (by rw [hmem]; exact hf) (by rw [hmem]; exact hraw) hv
  have hside : (m + 1) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left (by omega) _
  exact ⟨y, w, ((ha.seq hb').seq hy).mono
    ((charge_prepare m false).trans (Nat.mul_le_mul_left _ hside)), hyo, hyw, hys, hyl⟩

/-- Execute the odd-board solver. The central-cross adjustment and
the corresponding moves are included in the time bound. -/
theorem run_odd {m : ℕ} (q : Odd.State m) (x : Data CoreSize)
    (hu : 64 ≤ unitFor m) (hw : wide (unitFor m) ≤ m) (hb : m.log2 + 1 ≤ 2 * dense (unitFor m))
    (hd : x.regs dimReg = m) (hp : x.regs pivotReg = (q none none).toNat)
    (hf : FixedTables x.mem) (hraw : OddColors q x.mem)
    (hv : ∀ i j, valid (Odd.fourChoiceInput q (unitFor m) i j) = true) :
    ∃ y word, ExecWithin (wordWidth m) ProgramOdd x y (timeConstant * (2 * m + 1) ^ 2) ∧
      y.regs (oddBank Odd.FourChoiceRAM.SolverRAM.cursor) = base m 33 + word.length ∧
      Block.HoldsList (base m 33) (word.map Odd.FourChoiceRAM.PrefixRAM.encodeMove) y.mem ∧
      Odd.execute word q = (fun _ _ => false) ∧
      (word.length : ℝ) ≤ 6 * (m : ℝ) + 1 + budget m (unitFor m) := by
  have hm := (EmitRAM.wide_pos (by omega : 0 < unitFor m)).trans_le hw
  obtain ⟨a, ha, ham, har⟩ := parameters_exec x hm hd hp
  have hbit : (q none none).toNat ≤ 1 := by cases q none none <;> decide
  obtain ⟨b, hb', hbm, hbr⟩ := Startup.reg_exec true a hm hbit har
  have hmem : b.mem = x.mem := hbm.trans ham
  obtain ⟨hc, he, ho⟩ := Startup.odd_loaded q hbr
  obtain ⟨y, w, hy, hyo, hyw, hys, hyl⟩ := odd_exec q b hu hw hb (Startup.geometry_loaded hbr)
    (Startup.tail_loaded hbr) hc he ho (by rw [hmem]; exact hf) (by rw [hmem]; exact hraw) hv
  have hside : (m + 1) ^ 2 ≤ (2 * m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
  exact ⟨y, w, ((ha.seq hb').seq hy).mono
    ((charge_prepare m true).trans (Nat.mul_le_mul_left _ hside)), hyo, hyw, hys, hyl⟩


/-- For every positive slack, the fixed even-board program solves all
sufficiently large reachable boards in quadratic word-RAM time with
the 209871/319742 leading move coefficient. -/
theorem even_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (scramble : Word m) (x : Data CoreSize),
      let q := execute scramble (fun _ _ => solved)
      x.regs dimReg = m → x.regs pivotReg = 0 → FixedTables x.mem → EvenColors q x.mem →
      ∃ y word, ExecWithin (wordWidth m) ProgramEven x y (timeConstant * (2 * m) ^ 2) ∧
        y.regs (evenBank (EvenRAM.emitBank EmitRAM.dest)) = base m 33 + word.length ∧
        Block.HoldsList (base m 33) (word.map GroupedRAM.encodeMove) y.mem ∧
        execute word q = (fun _ _ => solved) ∧
        (word.length : ℝ) ≤ (coefficient + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  filter_upwards [integerUnit_eventually, budget_eventually ε hε] with m hw hbudget
  intro scramble x q hd hp hf hraw
  obtain ⟨y, word, hr, hn, hwords, hs, hl⟩ := run_even q x hw.1 hw.2.1 hw.2.2 hd hp hf hraw
    (execute_valid scramble (fun _ _ => solved) (fun _ _ => rfl))
  have hbudget' : budget m (unitFor m) + 7 * (m : ℝ) ≤
      (coefficient + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
    simpa only [widthUnitFor, Nat.floor_natCast, unitFor] using hbudget.2
  exact ⟨y, word, hr, hn, hwords, hs, hl.trans ((le_add_of_nonneg_right (by positivity)).trans hbudget')⟩

/-- The odd-board program achieves the same leading coefficient in
quadratic time, with its geometry and cross adjustment charged. -/
theorem odd_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (scramble : List (Odd.Move m)) (x : Data CoreSize),
      let q := Odd.execute scramble (fun _ _ => false)
      x.regs dimReg = m → x.regs pivotReg = (q none none).toNat →
      FixedTables x.mem → OddColors q x.mem →
      ∃ y word, ExecWithin (wordWidth m) ProgramOdd x y (timeConstant * (2 * m + 1) ^ 2) ∧
        y.regs (oddBank Odd.FourChoiceRAM.SolverRAM.cursor) = base m 33 + word.length ∧
        Block.HoldsList (base m 33) (word.map Odd.FourChoiceRAM.PrefixRAM.encodeMove) y.mem ∧
        Odd.execute word q = (fun _ _ => false) ∧
        (word.length : ℝ) ≤ (coefficient + ε) *
          (2 * (m : ℝ) + 1) ^ 2 / lg (2 * (m : ℝ) + 1) := by
  let c : ℝ := coefficient + ε / 2
  have hc : 0 < c := by unfold c coefficient; positivity
  let δ := (ε / 2) / c
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [integerUnit_eventually, budget_eventually (ε / 2) (by positivity), Odd.shift_side δ hδ,
    eventually_ge_atTop (1 : ℕ)] with m hwidth hbudget hshift hm
  intro scramble x q hd hp hf hraw
  obtain ⟨y, word, hr, hn, hwords, hs, hl⟩ := run_odd q x hwidth.1 hwidth.2.1 hwidth.2.2 hd hp hf hraw
    (Odd.fourChoiceInput_valid scramble (unitFor m))
  refine ⟨y, word, hr, hn, hwords, hs, ?_⟩
  let n := 2 * (m : ℝ)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfactor : c * (1 + δ) = coefficient + ε := by unfold δ; field_simp; unfold c; ring
  calc
    _ ≤ budget m (unitFor m) + 7 * (m : ℝ) := by linarith only [hl, hm']
    _ ≤ c * n ^ 2 / lg n := by simpa only [widthUnitFor, Nat.floor_natCast, unitFor] using hbudget.2
    _ ≤ c * ((1 + δ) * (n + 1) ^ 2 / lg (n + 1)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hshift hc.le
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, hfactor]

/-- The same machine-word size accommodates the fixed tables and scales
logarithmically in the side length. -/
theorem wordWidth_le_log (m : ℕ) :
    wordWidth m ≤ (256 * constantBits + 544) * (m.log2 + 1) := by
  have h : 256 * constantBits ≤ (256 * constantBits) * (m.log2 + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold wordWidth logBound
  calc
    _ = 256 * constantBits + 544 * (m.log2 + 1) := by ring
    _ ≤ (256 * constantBits) * (m.log2 + 1) + 544 * (m.log2 + 1) :=
      Nat.add_le_add_right h _
    _ = _ := by ring

end Rubik.Flat.FourChoice.RAMLayout
