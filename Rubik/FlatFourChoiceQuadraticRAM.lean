module

public import Rubik.FlatFourChoiceGeometrySetup
import Rubik.Slotnet61WidthRAM
import Mathlib.Tactic

/-! The full flat solvers, including all dimension-dependent descriptor
writes and score-table generation. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RAMLayout

open Cslib.WordRAM RAMRegions Geometry

attribute [local irreducible] fixedEnd routeTable BlockTable.blockSize

abbrev solverBank {r : ℕ} (h : r ≤ 512) : Fin r → Fin CoreSize :=
  RAMRegions.bank (34 : Fin 40) ∘ Fin.castLE h

theorem solverBank_inj {r : ℕ} (h : r ≤ 512) : Function.Injective (solverBank h) :=
  (RAMRegions.bank_injective _).comp (Fin.castLE_injective h)

abbrev evenBank : Fin 387 → Fin CoreSize := solverBank (by decide)
abbrev oddBank : Fin 431 → Fin CoreSize := solverBank (by decide)

def evenCode : Code .standard CoreSize := .seq setup (EvenRAM.code.rename evenBank)
def oddCode : Code .standard CoreSize := .seq setup (Odd.FourChoiceRAM.SolverRAM.code.rename oddBank)

def RuntimeConstant : ℕ := SetupCost + 16400

private theorem solve_bank_frame {r : ℕ} (h : r ≤ 512) (x y : Data CoreSize)
    (hf : ∀ i, i ∉ Set.range tailBank → (∀ k ∈ passes, i ∉ Set.range (RAMRegions.bank (slot k))) →
      y.regs i = x.regs i) : (y.comap (solverBank h)).regs = (x.comap (solverBank h)).regs := by
  funext i
  apply hf
  · rintro ⟨j, hj⟩
    exact RAMRegions.bank_disjoint (by decide : (13 : Fin 40) ≠ 34) _ _ hj
  · intro k _ hj
    obtain ⟨j, hj⟩ := hj
    exact RAMRegions.bank_disjoint
      (show slot k ≠ (34 : Fin 40) from fun he => by
        have hv : number k = 34 := congrArg Fin.val he
        have := (number_bounds k).2
        omega) _ _ hj

private theorem raw_fixed {m : ℕ} {a b : ℕ → ℕ} (h : RawFrame m a b) (hf : FixedTables a) :
    FixedTables b :=
  hf.frame (fun _ hp => h _ (hp.trans_le (show fixedEnd ≤ base m 7 from Nat.le_add_right ..)))

private theorem raw_orbits {m : ℕ} {a b : ℕ → ℕ} (h : RawFrame m a b)
    (q : Board (Fin m) (Fin m)) (hq : EvenColors q a) : EvenColors q b := by
  intro i j
  have hm := square_span m 1 (by decide)
  simp only [one_mul, pow_two] at hm
  have hspace := span_le (m := m) (s := 0) (t := 7) (by decide) hm
  have hrow := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hrow
  exact (h _ (by have := j.isLt; omega)).trans (hq i j)

private theorem raw_odd {m : ℕ} {a b : ℕ → ℕ} (h : RawFrame m a b)
    (q : Odd.State m) (hq : OddColors q a) : OddColors q b := by
  have hm := square_span m 1 (by decide)
  simp only [one_mul, pow_two] at hm
  have hs := span_le (m := m) (s := 1) (t := 7) (by decide) hm
  have hp : 2 * m ≤ pitch m := line_span m 2 (by decide)
  have hl : m ≤ pitch m := (by omega : m ≤ 2 * m).trans hp
  have hf {s : ℕ} (hs : s < 7) {d : ℕ} (hd : d < pitch m) :
      b (base m s + d) = a (base m s + d) :=
    h _ ((Nat.add_lt_add_left hd _).trans_le (span_le hs le_rfl))
  have hf₂ (i : Fin m) (e : Bool) : 2 * i.val + e.toNat < pitch m := by
    cases e <;> simp <;> have := i.isLt <;> omega
  refine ⟨?_, ?_, ?_, fun i => (hf (by decide) (i.isLt.trans_le hl)).trans (hq.packedRows i),
    fun j => (hf (by decide) (j.isLt.trans_le hl)).trans (hq.packedCols j),
    (h _ (base_lt (by decide))).trans hq.pivot⟩
  · intro i j
    have hrow := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hrow
    exact (h _ (by have := j.isLt; omega)).trans (hq.raw i j)
  · intro i e
    rw [Nat.add_assoc]
    exact (hf (by decide) (hf₂ i e)).trans (by simpa only [Nat.add_assoc] using hq.rows i e)
  · intro j e
    rw [Nat.add_assoc]
    exact (hf (by decide) (hf₂ j e)).trans (by simpa only [Nat.add_assoc] using hq.cols j e)

private theorem charged {m : ℕ} (_h : 0 < m) :
    SetupCost * (m + 1) ^ 2 + (16222 * m ^ 2 + 174) ≤ RuntimeConstant * (m + 1) ^ 2 := by
  have hp : m ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ m) 2
  have hq : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  unfold RuntimeConstant
  rw [Nat.add_mul]
  omega

theorem even_exec {m : ℕ} (q : Board (Fin m) (Fin m)) (x : Data CoreSize)
    (hu : 64 ≤ unitFor m) (hw : wide (unitFor m) ≤ m) (hb : m.log2 + 1 ≤ 2 * dense (unitFor m))
    (hg : Registers m (unitFor m) x) (ht : TailRegisters m x)
    (hc : CoreRegisters m (unitFor m) ((x.comap evenBank).comap EvenRAM.coreBank))
    (he : MoveRegisters m (unitFor m) ((x.comap evenBank).comap EvenRAM.emitBank))
    (hd : ((x.comap evenBank).comap EvenRAM.emitBank).regs EmitRAM.dest = base m 33)
    (hf : FixedTables x.mem) (hraw : EvenColors q x.mem) (hv : ∀ i j, valid (q i j) = true) :
    ∃ y word, ExecWithin (wordWidth m) evenCode x y (RuntimeConstant * (m + 1) ^ 2) ∧
      y.regs (evenBank (EvenRAM.emitBank EmitRAM.dest)) = base m 33 + word.length ∧
      Block.HoldsList (base m 33) (word.map GroupedRAM.encodeMove) y.mem ∧
      execute word q = (fun _ _ => solved) ∧ (word.length : ℝ) ≤ budget m (unitFor m) := by
  have hu' : 0 < unitFor m := by omega
  have hm := (EmitRAM.wide_pos hu').trans_le hw
  obtain ⟨a, ha, hah, ham, _, hat, haf, har⟩ := setup_exec hu hw x hg ht
  have hr := solve_bank_frame (by decide : 387 ≤ 512) x a har
  let z := a.comap evenBank
  have hi := even_ready q z hu' hu hw (wide_le_log m) hb
    (hc.congr (funext (fun i => congrFun hr (EvenRAM.coreBank i))))
    (he.congr (fun i _ => congrFun hr (EvenRAM.emitBank i)))
    ((congrFun hr (EvenRAM.emitBank EmitRAM.dest)).trans hd)
    (raw_fixed haf hf) (raw_orbits haf q hraw) hah hat ham
  have he' : ∃ y, ExecWithin (wordWidth m) EvenRAM.code z y (16120 * m ^ 2 + 18) ∧
      ∃ word, y.regs (EvenRAM.emitBank EmitRAM.dest) = base m 33 + word.length ∧
        Block.HoldsList (base m 33) (word.map GroupedRAM.encodeMove) y.mem ∧
        execute word q = (fun _ _ => solved) ∧ (word.length : ℝ) ≤ budget m (unitFor m) := by
    obtain ⟨y, w, hr, hp⟩ := EvenRAM.exec (even m (unitFor m)) q z hu' hi hm hu hw hb hv
    exact ⟨y, hr, w, hp⟩
  obtain ⟨y, hy, ⟨w, hyd, hyw, hys, hyl⟩, _⟩ :=
    ExecWithin.rename_post (x := a) (solverBank_inj (by decide : 387 ≤ 512)) he'
  have hk : 16120 * m ^ 2 + 18 ≤ 16222 * m ^ 2 + 174 := by omega
  exact ⟨y, w, (ha.seq hy).mono ((Nat.add_le_add_left hk _).trans (charged hm)), hyd, hyw, hys, hyl⟩


private theorem odd_regs_congr {m : ℕ} {q : Odd.State m} {x y : Data 431}
    (h : OddRegisters q x) (he : y.regs = x.regs) : OddRegisters q y := by
  rcases x with ⟨xr, xm⟩
  rcases y with ⟨yr, ym⟩
  change yr = xr at he
  subst yr
  cases h
  constructor
  · rename_i h _ _ _ _ _ _ _ _ _
    cases h
    constructor <;> assumption
  all_goals assumption

theorem odd_exec {m : ℕ} (q : Odd.State m) (x : Data CoreSize)
    (hu : 64 ≤ unitFor m) (hw : wide (unitFor m) ≤ m) (hb : m.log2 + 1 ≤ 2 * dense (unitFor m))
    (hg : Registers m (unitFor m) x) (ht : TailRegisters m x)
    (hc : CoreRegisters m (unitFor m) ((x.comap oddBank).comap Odd.FourChoiceRAM.SolverRAM.coreBank))
    (he : MoveRegisters m (unitFor m) ((x.comap oddBank).comap Odd.FourChoiceRAM.SolverRAM.emitBank))
    (ho : OddRegisters q (x.comap oddBank))
    (hf : FixedTables x.mem) (hraw : OddColors q x.mem)
    (hv : ∀ i j, valid (Odd.fourChoiceInput q (unitFor m) i j) = true) :
    ∃ y word, ExecWithin (wordWidth m) oddCode x y (RuntimeConstant * (m + 1) ^ 2) ∧
      y.regs (oddBank Odd.FourChoiceRAM.SolverRAM.cursor) = base m 33 + word.length ∧
      Block.HoldsList (base m 33) (word.map Odd.FourChoiceRAM.PrefixRAM.encodeMove) y.mem ∧
      Odd.execute word q = (fun _ _ => false) ∧
      (word.length : ℝ) ≤ 6 * (m : ℝ) + 1 + budget m (unitFor m) := by
  have hu' : 0 < unitFor m := by omega
  have hm := (EmitRAM.wide_pos hu').trans_le hw
  obtain ⟨a, ha, hah, ham, hao, hat, haf, har⟩ := setup_exec hu hw x hg ht
  have hr := solve_bank_frame (by decide : 431 ≤ 512) x a har
  let z := a.comap oddBank
  have hor : OddRegisters q z := odd_regs_congr ho hr
  have hi := odd_ready q z hu' hu hw (wide_le_log m) hb
    (hc.congr (funext (fun i => congrFun hr (Odd.FourChoiceRAM.SolverRAM.coreBank i))))
    (he.congr (fun i _ => congrFun hr (Odd.FourChoiceRAM.SolverRAM.emitBank i)))
    hor (raw_fixed haf hf) (raw_odd haf q hraw) hah hat ham hao
  have he' : ∃ y, ExecWithin (wordWidth m) Odd.FourChoiceRAM.SolverRAM.code z y (16222 * m ^ 2 + 174) ∧
      ∃ word, y.regs Odd.FourChoiceRAM.SolverRAM.cursor = base m 33 + word.length ∧
        Block.HoldsList (base m 33) (word.map Odd.FourChoiceRAM.PrefixRAM.encodeMove) y.mem ∧
        Odd.execute word q = (fun _ _ => false) ∧
        (word.length : ℝ) ≤ 6 * (m : ℝ) + 1 + budget m (unitFor m) := by
    obtain ⟨y, w, hr, hp⟩ := Odd.FourChoiceRAM.SolverRAM.exec (odd m (unitFor m)) q z hu' hi hm hu hw hb hv
    exact ⟨y, hr, w, hp⟩
  obtain ⟨y, hy, ⟨w, hyd, hyw, hys, hyl⟩, _⟩ :=
    ExecWithin.rename_post (x := a) (solverBank_inj (by decide : 431 ≤ 512)) he'
  exact ⟨y, w, (ha.seq hy).mono (charged hm), hyd, hyw, hys, hyl⟩

/-- The RAM word size grows logarithmically in the board dimension.
The large fixed term accounts for addressing the dimension-independent tables. -/
theorem wordWidth_le (m : ℕ) :
    wordWidth m ≤ (256 * constantBits + 544) * (m.log2 + 1) := by
  have h : 1 ≤ logBound m := by unfold logBound; omega
  have hl := Nat.mul_le_mul_left (256 * constantBits) h
  simp only [mul_one] at hl
  unfold wordWidth
  change 256 * (constantBits + 2 * logBound m) + 32 * logBound m ≤
    (256 * constantBits + 544) * logBound m
  rw [Nat.add_mul, Nat.mul_add]
  omega

end Rubik.Flat.FourChoice.RAMLayout
