module

public import Rubik.Slotnet61OddPaddingSetup
public import Rubik.Slotnet61PrependGeometry
import Mathlib.Tactic

/-! The odd solver generates both the center geometry and the descriptors
for expanding the odd cube into its padded even representation. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.OddGeometryRAM

open Cslib.WordRAM IntegerScores CoreRAM Filter

def coreBank : Fin 265 → Fin 422 := OddPaddingSetup.solverBank ∘ OddRAM.solveBank

def code : Code .standard 1032 := PrependGeometry.code coreBank OddPaddingSetup.code

/-- A logarithmic word width determined from the input dimensions and fixed table sizes. -/
def wordWidth (m n bound : ℕ) : ℕ :=
  (Odd.RawSolverRAM.constantWords n bound + 3).log2 + CoreRAM.extraWords.log2 + 2952 * ((m + 2).log2 + 1) + 75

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
  let inner := Fin.append pre.regs (Fin.append (OddRAM.paddingRegisters m n bound) (waitingRegs l))
  let input := fun a =>
    if a < CenterSolverRAM.headerBase m ∨ (Odd.RawSolverRAM.selectLayout m 1 n bound).keys ≤ a then pre.mem a
    else 0
  ⟨Fin.append (OddPaddingSetup.registers m n bound) inner, fun a =>
    if a < OddRAM.paddingDesc m n bound then OddRAM.paddingMemory m n bound input a else 0⟩

noncomputable def prepare {m n : ℕ} (bound : ℕ) (e : Odd.Sticker 1 ≃ Fin n)
    (rank : EvenWires ≃ Fin letters) (q : Odd.State m) : Data 1032 :=
  PrependGeometry.prepare (raw := OddRAM.paddedBase m n bound) (floor := OddRAM.floor m n bound)
    (Nat.le_succ m) rank (waiting bound e q)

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
    (rank : EvenWires ≃ Fin letters) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      let l := OddRAM.layout m n bound
      let q := Odd.execute scramble Odd.solved
      ∃ (y : Data 1032) (suffix : List (Move (m + 1))),
        ExecWithin (wordWidth m n bound) code (prepare bound e rank q) y
          ((PrependGeometry.timeCoeff + 410 + OddRAM.timeCoeff bound) * (m + 2) ^ 2) ∧
        Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
        let z := (y.comap PrependGeometry.solverBank).comap OddPaddingSetup.solverBank
        z.regs (OddRAM.solveBank CoreRAM.dest) = l.output + suffix.length ∧
        let word := OddRAM.decodePrefix m n bound z ++ sampleOddRows (OddRAM.samples m n bound rank z) ++
          suffix.map Odd.collapseMove
        Odd.execute word q = Odd.solved ∧ (word.length : ℝ) ≤ (14333 / 1000 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) := by
  filter_upwards [OddRAM.bounds_eventually n bound ε hε, eventually_ge_atTop (62 : ℕ)] with m hbnd hm
  intro scramble
  obtain ⟨hside, hu, htime, hw, hmoves⟩ := hbnd
  let l := OddRAM.layout m n bound
  let q := Odd.execute scramble Odd.solved
  let pre := Odd.RawSolverRAM.prepare 1 bound e q
  let p := waiting bound e q
  let hd : m ≤ m + 1 := Nat.le_succ m
  let raw := OddRAM.paddedBase m n bound
  let f := OddRAM.floor m n bound
  let w := wordWidth m n bound
  let pair := Fin.append (OddRAM.paddingRegisters m n bound) (waitingRegs l)
  have hpreg : (p.comap OddPaddingSetup.solverBank).regs = Fin.append pre.regs pair :=
    append_registers_right (OddPaddingSetup.registers m n bound) (Fin.append pre.regs pair) p.mem
  have hp : (p.comap coreBank).regs = waitingRegs l := by
    funext i
    exact (congrFun hpreg (OddRAM.solveBank i)).trans ((Fin.append_right pre.regs pair _).trans
      (Fin.append_right (OddRAM.paddingRegisters m n bound) (waitingRegs l) i))
  have hc : raw + 24 * ((m + 1) * (m + 1)) ≤ f := le_rfl
  obtain ⟨x, hx, hg, hcore, hregs, hmem⟩ :=
    PrependGeometry.exec (prior := OddRAM.paddingWidth m n bound) hd (by omega) hu rank coreBank core_inj p hp hc hw
  let x' := x.comap PrependGeometry.solverBank
  have hgen : (x'.comap OddPaddingSetup.generatorBank).regs = OddPaddingSetup.registers m n bound := by
    funext i
    have hi : (OddPaddingSetup.generatorBank i).val < 157 := i.isLt.trans (by decide)
    exact (hregs _ (fun j => separated j _ hi)).trans
      (Fin.append_left (OddPaddingSetup.registers m n bound) (Fin.append pre.regs pair) i)
  obtain ⟨t, ht, hwords, hframe, htreg⟩ :=
    OddPaddingSetup.generate x' ((le_max_left _ _).trans hw) hgen
  let t' := t.comap OddPaddingSetup.solverBank
  have hpRegs : (t'.comap OddRAM.preprocessBank).regs = pre.regs := by
    funext i
    let j := OddPaddingSetup.solverBank (OddRAM.preprocessBank i)
    have hi : j.val < 157 := by
      change 12 + i.val < 157
      have := i.isLt
      omega
    exact (congrFun htreg _).trans ((hregs j (fun k => separated k j hi)).trans
      ((congrFun hpreg _).trans (Fin.append_left pre.regs pair i)))
  have hpadRegs : (t'.comap OddRAM.paddingBank).regs = OddRAM.paddingRegisters m n bound := by
    funext i
    let j := OddPaddingSetup.solverBank (OddRAM.paddingBank i)
    have hi : j.val < 157 := by
      change 12 + (137 + i.val) < 157
      have := i.isLt
      omega
    exact (congrFun htreg _).trans ((hregs j (fun k => separated k j hi)).trans
      ((congrFun hpreg _).trans ((Fin.append_right pre.regs pair _).trans
        (Fin.append_left (OddRAM.paddingRegisters m n bound) (waitingRegs l) i))))
  have hCore : (t'.comap OddRAM.solveBank).regs = initialRegs l hd := by
    funext i
    exact (congrFun htreg (OddRAM.solveBank i)).trans (congrFun hcore i)
  have hrawTop : OddRAM.paddedBase m n bound ≤ f := Nat.le_add_right ..
  have hOld : ∀ a < f,
      (a < CenterSolverRAM.headerBase m ∨ (Odd.RawSolverRAM.selectLayout m 1 n bound).keys ≤ a) →
      t'.mem a = OddRAM.paddingMemory m n bound pre.mem a := by
    intro a ha hRead
    change t.mem a = _
    by_cases hlo : a < OddRAM.paddingDesc m n bound
    · rw [hframe a (.inl hlo)]
      change x.mem a = _
      rw [hmem a ha]
      change (if a < OddRAM.paddingDesc m n bound then
        OddRAM.paddingMemory m n bound (fun k => if
          k < CenterSolverRAM.headerBase m ∨ (Odd.RawSolverRAM.selectLayout m 1 n bound).keys ≤ k
          then pre.mem k else 0) a else 0) = _
      simp only [ite_eq_left hlo, OddRAM.paddingMemory, ite_eq_left hRead]
    · by_cases hhi : a < OddRAM.paddedBase m n bound
      · let lo := OddRAM.paddingDesc m n bound
        let i := a - lo
        have he : lo + i = a := Nat.add_sub_of_le (Nat.le_of_not_gt hlo)
        have him : i < OddPaddingRAM.count m := by
          change a < lo + OddPaddingRAM.count m at hhi
          omega
        rw [← he]
        exact (hwords i him).trans (OddPaddingSetup.padding_value m n bound _ i him).symm
      · have hf : a - OddRAM.paddingDesc m n bound ≥ OddPaddingRAM.count m := by
          change ¬a < OddRAM.paddingDesc m n bound + OddPaddingRAM.count m at hhi
          omega
        have hDefault : OddRAM.defaultBase m n bound ≤ a :=
          (Nat.le_add_right ..).trans (Nat.le_of_not_gt hlo)
        have hout : (OddPaddingRAM.addresses m (OddRAM.defaultBase m n bound))[a -
            OddRAM.paddingDesc m n bound]? = none := List.getElem?_eq_none (by rwa [OddPaddingRAM.addresses_length])
        have hv : OddRAM.paddingMemory m n bound pre.mem a = 0 := by
          simp only [OddRAM.paddingMemory, not_lt.mpr hDefault, ite_false, dite_eq_right hlo, hout, Option.getD_none]
        rw [hv]
        exact (hframe a (.inr (Nat.le_of_not_gt hhi))).trans ((hmem a ha).trans (ite_eq_right hlo))
  have hGeom : Geometry l hd rank t'.mem :=
    geometry_frame hd rank hg (fun a ha => hframe a (.inr (hrawTop.trans ha)))
  obtain ⟨z, suffix, hz, hword, hdest, hsolve, hlength⟩ :=
    OddRAM.exec_from hside hu e hb rank hw scramble t' hpRegs hpadRegs hCore hOld hGeom
  obtain ⟨k, hk, hproj, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 410 12)
    (Q := fun k' => k' = z) ⟨z, hz, rfl⟩
  have hpadSolver : ExecWithin w OddPaddingSetup.code x' k
      ((17 * OddPaddingRAM.count m + 2) +
        (Odd.RawSolverRAM.preprocessingTime m bound + (8 * OddPaddingRAM.count m + 2) + CoreRAM.time l hd)) :=
    ht.seq hk
  obtain ⟨y, hy, htarget, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 422 610)
    (Q := fun y' => y' = k) ⟨k, hpadSolver, rfl⟩
  let sq := (m + 2) ^ 2
  have hcost : PrependGeometry.timeCoeff * sq +
      ((17 * OddPaddingRAM.count m + 2) +
        (Odd.RawSolverRAM.preprocessingTime m bound + (8 * OddPaddingRAM.count m + 2) + CoreRAM.time l hd)) ≤
      (PrependGeometry.timeCoeff + 410 + OddRAM.timeCoeff bound) * sq := calc
    _ ≤ PrependGeometry.timeCoeff * sq + (410 * sq + OddRAM.timeCoeff bound * sq) :=
      Nat.add_le_add_left (Nat.add_le_add (padding_cost m) htime) _
    _ = _ := by simp only [Nat.add_mul, Nat.add_assoc]
  have hFinal : (y.comap PrependGeometry.solverBank).comap OddPaddingSetup.solverBank = z :=
    (congrArg (fun x => x.comap OddPaddingSetup.solverBank) htarget).trans hproj
  refine ⟨y, suffix, (hx.seq hy).mono hcost, ?_, ?_, ?_, ?_⟩
  · have hyMem : y.mem = z.mem := congrArg Data.mem hFinal
    rw [hyMem]
    exact hword
  · simpa only [hFinal] using hdest
  · simpa only [hFinal] using hsolve
  · simpa only [hFinal] using hlength.trans hmoves

end Rubik.Cube.Slotnet61.OddGeometryRAM
