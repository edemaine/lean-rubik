module

public import Rubik.Slotnet61OddPaddingSetup
public import Rubik.Slotnet61LookaheadPrepend
public import Rubik.Slotnet61LookaheadOddRAM
import all Rubik.Slotnet61OddGeometryRAM
import Mathlib.Tactic

/-! The odd solver generates both the center geometry and the descriptors
for expanding the odd cube into its padded even representation. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.OddSolver

open Cslib.WordRAM IntegerScores Filter
open Rubik.Cube.Slotnet61.OddRAM (solveBank preprocessBank decodePrefix paddingBank)
open CoreRAM (dest append_registers_left append_registers_right)
open scoped Topology

def coreBank : Fin 265 → Fin 422 := OddPaddingSetup.solverBank ∘ solveBank

def paddedCode : Code .standard 422 := .seq
  (OddPaddingDescriptors.code.rename OddPaddingSetup.generatorBank)
  (OddRAM.code.rename OddPaddingSetup.solverBank)

def code : Code .standard 3099 := Prepend.code coreBank paddedCode

/-- A logarithmic word width determined from the input dimensions and fixed table sizes. -/
def wordWidth (m n bound : ℕ) : ℕ :=
  (Odd.RawSolverRAM.constantWords n bound + 3).log2 + Core.extraWords.log2 + 179200000269 * ((m + 2).log2 + 1) + 75

private theorem core_inj : Function.Injective coreBank :=
  (Fin.natAdd_injective 410 12).comp ((Fin.natAdd_injective 273 137).comp (Fin.natAdd_injective 265 8))

private theorem separated (i : Fin 265) (j : Fin 422) (h : j.val < 157) : coreBank i ≠ j := by
  intro he
  have hv := congrArg Fin.val he
  change 12 + (137 + (8 + i.val)) = j.val at hv
  omega

noncomputable def waiting {m n : ℕ} (bound : ℕ) (e : Odd.Sticker 1 ≃ Fin n) (q : Odd.State m) : Data 422 :=
  let pre := Odd.RawSolverRAM.prepare 1 bound e q
  let l := OddRAM.layout m n bound
  let inner := Fin.append pre.regs (Fin.append (Rubik.Cube.Slotnet61.OddRAM.paddingRegisters m n bound) (Core.waitingRegs l))
  let input := fun a =>
    if a < CenterSolverRAM.headerBase m ∨ (Odd.RawSolverRAM.selectLayout m 1 n bound).keys ≤ a then pre.mem a
    else 0
  ⟨Fin.append (OddPaddingSetup.registers m n bound) inner, fun a =>
    if a < Rubik.Cube.Slotnet61.OddRAM.paddingDesc m n bound then Rubik.Cube.Slotnet61.OddRAM.paddingMemory m n bound input a else 0⟩

noncomputable def prepare {m n : ℕ} (bound : ℕ) (e : Odd.Sticker 1 ≃ Fin n)
    (policy : RoutingPolicy) (rank : EvenWires ≃ Fin letters) (q : Odd.State m) : Data 3099 :=
  Prepend.prepare (raw := Rubik.Cube.Slotnet61.OddRAM.paddedBase m n bound) (floor := Rubik.Cube.Slotnet61.OddRAM.floor m n bound)
    (Nat.le_succ m) policy rank (waiting bound e q)

private theorem padding_cost (m : ℕ) : 17 * OddPaddingRAM.count m + 2 ≤ 410 * (m + 2) ^ 2 := by
  have hs : (m + 1) * (m + 1) ≤ (m + 2) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hp : 1 ≤ (m + 2) ^ 2 := pow_pos (by omega : 0 < m + 2) _
  change 17 * (24 * ((m + 1) * (m + 1))) + 2 ≤ _
  omega

set_option maxHeartbeats 1200000 in
/-- Quadratic native execution including center and padding geometry setup. -/
theorem solve_eventually {n bound : ℕ} (e : Odd.Sticker 1 ≃ Fin n) (hb : Odd.exceptionalConstant ≤ bound)
    {policy : RoutingPolicy} (rates : CertifiedRates policy) (rank : EvenWires ≃ Fin letters) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      let l := OddRAM.layout m n bound
      let q := Odd.execute scramble Odd.solved
      ∃ (y : Data 3099) (suffix : List (Move (m + 1))),
        ExecWithin (wordWidth m n bound) code (prepare bound e policy rank q) y
          ((Prepend.timeCoeff + 410 + OddRAM.timeCoeff bound) * (m + 2) ^ 2) ∧
        Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
        let z := (y.comap Prepend.solverBank).comap OddPaddingSetup.solverBank
        z.regs (solveBank dest) = l.output + suffix.length ∧
        let word := decodePrefix m n bound z ++ sampleOddRows (OddRAM.samples m n bound rank z) ++
          suffix.map Odd.collapseMove
        Odd.execute word q = Odd.solved ∧ (word.length : ℝ) ≤ (1363744 / 100000 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) := by
  filter_upwards [OddRAM.bounds_eventually n bound ε hε, eventually_ge_atTop (486 : ℕ)] with m hbnd hm
  intro scramble
  obtain ⟨hside, hu, hbase, htime, hw, hmoves⟩ := hbnd
  let l := OddRAM.layout m n bound
  let q := Odd.execute scramble Odd.solved
  let pre := Odd.RawSolverRAM.prepare 1 bound e q
  let p := waiting bound e q
  let hd : m ≤ m + 1 := Nat.le_succ m
  let raw := Rubik.Cube.Slotnet61.OddRAM.paddedBase m n bound
  let f := Rubik.Cube.Slotnet61.OddRAM.floor m n bound
  let w := wordWidth m n bound
  let pair := Fin.append (Rubik.Cube.Slotnet61.OddRAM.paddingRegisters m n bound) (Core.waitingRegs l)
  have hpreg : (p.comap OddPaddingSetup.solverBank).regs = Fin.append pre.regs pair :=
    append_registers_right (OddPaddingSetup.registers m n bound) (Fin.append pre.regs pair) p.mem
  have hp : (p.comap coreBank).regs = Core.waitingRegs l := by
    funext i
    exact (congrFun hpreg (solveBank i)).trans ((Fin.append_right pre.regs pair _).trans
      (Fin.append_right (Rubik.Cube.Slotnet61.OddRAM.paddingRegisters m n bound) (Core.waitingRegs l) i))
  have hc : raw + 24 * ((m + 1) * (m + 1)) ≤ f := le_rfl
  obtain ⟨x, hx, hg, hcore, hregs, hmem⟩ :=
    Prepend.exec (prior := Rubik.Cube.Slotnet61.OddRAM.paddingWidth m n bound) hd (by omega) hu hbase policy rank coreBank core_inj p hp hc hw
  let x' := x.comap Prepend.solverBank
  have hgen : (x'.comap OddPaddingSetup.generatorBank).regs = OddPaddingSetup.registers m n bound := by
    funext i
    have hi : (OddPaddingSetup.generatorBank i).val < 157 := i.isLt.trans (by decide)
    exact (hregs _ (fun j => separated j _ hi)).trans
      (Fin.append_left (OddPaddingSetup.registers m n bound) (Fin.append pre.regs pair) i)
  obtain ⟨t, ht, hwords, hframe, htreg⟩ :=
    OddPaddingSetup.generate x' ((le_max_left _ _).trans hw) hgen
  let t' := t.comap OddPaddingSetup.solverBank
  have hpRegs : (t'.comap preprocessBank).regs = pre.regs := by
    funext i
    let j := OddPaddingSetup.solverBank (preprocessBank i)
    have hi : j.val < 157 := by
      change 12 + i.val < 157
      have := i.isLt
      omega
    exact (congrFun htreg _).trans ((hregs j (fun k => separated k j hi)).trans
      ((congrFun hpreg _).trans (Fin.append_left pre.regs pair i)))
  have hpadRegs : (t'.comap paddingBank).regs = Rubik.Cube.Slotnet61.OddRAM.paddingRegisters m n bound := by
    funext i
    let j := OddPaddingSetup.solverBank (paddingBank i)
    have hi : j.val < 157 := by
      change 12 + (137 + i.val) < 157
      have := i.isLt
      omega
    exact (congrFun htreg _).trans ((hregs j (fun k => separated k j hi)).trans
      ((congrFun hpreg _).trans ((Fin.append_right pre.regs pair _).trans
        (Fin.append_left (Rubik.Cube.Slotnet61.OddRAM.paddingRegisters m n bound) (Core.waitingRegs l) i))))
  have hCore : (t'.comap solveBank).regs = Core.initialRegs l hd := by
    funext i
    exact (congrFun htreg (solveBank i)).trans (congrFun hcore i)
  have hrawTop : Rubik.Cube.Slotnet61.OddRAM.paddedBase m n bound ≤ f := Nat.le_add_right ..
  have hOld : ∀ a < f,
      (a < CenterSolverRAM.headerBase m ∨ (Odd.RawSolverRAM.selectLayout m 1 n bound).keys ≤ a) →
      t'.mem a = Rubik.Cube.Slotnet61.OddRAM.paddingMemory m n bound pre.mem a := by
    intro a ha hRead
    change t.mem a = _
    by_cases hlo : a < Rubik.Cube.Slotnet61.OddRAM.paddingDesc m n bound
    · rw [hframe a (.inl hlo)]
      change x.mem a = _
      rw [hmem a ha]
      change (if a < Rubik.Cube.Slotnet61.OddRAM.paddingDesc m n bound then
        Rubik.Cube.Slotnet61.OddRAM.paddingMemory m n bound (fun k => if
          k < CenterSolverRAM.headerBase m ∨ (Odd.RawSolverRAM.selectLayout m 1 n bound).keys ≤ k
          then pre.mem k else 0) a else 0) = _
      simp only [ite_eq_left hlo, Rubik.Cube.Slotnet61.OddRAM.paddingMemory, ite_eq_left hRead]
    · by_cases hhi : a < Rubik.Cube.Slotnet61.OddRAM.paddedBase m n bound
      · let lo := Rubik.Cube.Slotnet61.OddRAM.paddingDesc m n bound
        let i := a - lo
        have he : lo + i = a := Nat.add_sub_of_le (Nat.le_of_not_gt hlo)
        have him : i < OddPaddingRAM.count m := by
          change a < lo + OddPaddingRAM.count m at hhi
          omega
        rw [← he]
        exact (hwords i him).trans (OddPaddingSetup.padding_value m n bound _ i him).symm
      · have hf : a - Rubik.Cube.Slotnet61.OddRAM.paddingDesc m n bound ≥ OddPaddingRAM.count m := by
          change ¬a < Rubik.Cube.Slotnet61.OddRAM.paddingDesc m n bound + OddPaddingRAM.count m at hhi
          omega
        have hDefault : Rubik.Cube.Slotnet61.OddRAM.defaultBase m n bound ≤ a :=
          (Nat.le_add_right ..).trans (Nat.le_of_not_gt hlo)
        have hout : (OddPaddingRAM.addresses m (Rubik.Cube.Slotnet61.OddRAM.defaultBase m n bound))[a -
            Rubik.Cube.Slotnet61.OddRAM.paddingDesc m n bound]? = none := List.getElem?_eq_none (by rwa [OddPaddingRAM.addresses_length])
        have hv : Rubik.Cube.Slotnet61.OddRAM.paddingMemory m n bound pre.mem a = 0 := by
          simp only [Rubik.Cube.Slotnet61.OddRAM.paddingMemory, not_lt.mpr hDefault, ite_false, dite_eq_right hlo, hout, Option.getD_none]
        rw [hv]
        exact (hframe a (.inr (Nat.le_of_not_gt hhi))).trans ((hmem a ha).trans (ite_eq_right hlo))
  have hGeom : Core.Geometry l f policy hd rank t'.mem :=
    Core.geometry_frame hd policy rank hg (fun a ha => hframe a (.inr (hrawTop.trans ha)))
  obtain ⟨z, suffix, hz, hword, hdest, hsolve, hlength⟩ :=
    OddRAM.exec_from hside hu hbase rates e hb rank hw scramble t' hpRegs hpadRegs hCore hOld hGeom
  obtain ⟨k, hk, hproj, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 410 12)
    (Q := fun k' => k' = z) ⟨z, hz, rfl⟩
  have hpadSolver : ExecWithin w paddedCode x' k
      ((17 * OddPaddingRAM.count m + 2) +
        (Odd.RawSolverRAM.preprocessingTime m bound + (8 * OddPaddingRAM.count m + 2) + Core.time l hd)) :=
    ht.seq hk
  obtain ⟨y, hy, htarget, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 422 2677)
    (Q := fun y' => y' = k) ⟨k, hpadSolver, rfl⟩
  let sq := (m + 2) ^ 2
  have hcost : Prepend.timeCoeff * sq +
      ((17 * OddPaddingRAM.count m + 2) +
        (Odd.RawSolverRAM.preprocessingTime m bound + (8 * OddPaddingRAM.count m + 2) + Core.time l hd)) ≤
      (Prepend.timeCoeff + 410 + OddRAM.timeCoeff bound) * sq := calc
    _ ≤ Prepend.timeCoeff * sq + (410 * sq + OddRAM.timeCoeff bound * sq) :=
      Nat.add_le_add_left (Nat.add_le_add (padding_cost m) htime) _
    _ = _ := by simp only [Nat.add_mul, Nat.add_assoc]
  have hFinal : (y.comap Prepend.solverBank).comap OddPaddingSetup.solverBank = z :=
    (congrArg (fun x => x.comap OddPaddingSetup.solverBank) htarget).trans hproj
  refine ⟨y, suffix, (hx.seq hy).mono hcost, ?_, ?_, ?_, ?_⟩
  · have hyMem : y.mem = z.mem := congrArg Data.mem hFinal
    rw [hyMem]
    exact hword
  · simpa only [hFinal] using hdest
  · simpa only [hFinal] using hsolve
  · simpa only [hFinal] using hlength.trans hmoves

end Rubik.Cube.Slotnet61.Lookahead.OddSolver
