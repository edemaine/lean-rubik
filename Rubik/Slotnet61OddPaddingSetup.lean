module

public import Rubik.Slotnet61RawQuadratic
public import Rubik.Slotnet61OddPaddingDescriptors
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Run odd-padding descriptor generation within the solver's instruction budget. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.OddPaddingSetup

open Cslib.WordRAM IntegerScores Filter

def generatorBank (i : Fin 12) : Fin 422 := Fin.castAdd 410 i
def solverBank (i : Fin 410) : Fin 422 := Fin.natAdd 12 i

def code : Code .standard 422 := .seq (OddPaddingDescriptors.code.rename generatorBank)
  (OddRAM.code.rename solverBank)

def registers (m n bound : ℕ) : Fin 12 → ℕ :=
  ![0, OddPaddingRAM.count m, OddRAM.paddingDesc m n bound, m, m + 1,
    OddRAM.defaultBase m n bound, 1, 24, 0, 0, 0, 0]

noncomputable def prepare {m n : ℕ} (bound : ℕ) (e : Odd.Sticker 1 ≃ Fin n)
    (rank : EvenWires ≃ Fin letters) (q : Odd.State m) : Data 422 :=
  let p := OddRAM.prepare bound e rank q
  ⟨Fin.append (registers m n bound) p.regs, fun a =>
    if OddRAM.paddingDesc m n bound ≤ a ∧ a < OddRAM.paddedBase m n bound then 0 else p.mem a⟩

private theorem bank_injective : Function.Injective generatorBank := Fin.castAdd_injective 12 410

private theorem solver_injective : Function.Injective solverBank :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem banks_separate (i : Fin 12) (j : Fin 410) : generatorBank i ≠ solverBank j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = 12 + j.val at he
  have := i.isLt
  omega

theorem padding_value (m n bound : ℕ) (mem : ℕ → ℕ) (i : ℕ) (hi : i < OddPaddingRAM.count m) :
    OddRAM.paddingMemory m n bound mem (OddRAM.paddingDesc m n bound + i) =
      OddPaddingRAM.readAddress m (OddRAM.defaultBase m n bound) i := by
  have hd : OddRAM.paddingDesc m n bound ≤ OddRAM.paddingDesc m n bound + i := Nat.le_add_right ..
  have hb : OddRAM.defaultBase m n bound ≤ OddRAM.paddingDesc m n bound + i :=
    (Nat.le_add_right ..).trans hd
  have hx : i < (OddPaddingRAM.addresses m (OddRAM.defaultBase m n bound)).length := by
    rwa [OddPaddingRAM.addresses_length]
  simp only [OddRAM.paddingMemory, not_lt.mpr hb, not_lt.mpr hd, ite_false, dite_false,
    Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem hx, Option.getD_some]
  simp only [OddPaddingRAM.addresses, List.getElem_map, List.getElem_range]

/-- Fill the odd padding descriptor interval and preserve the remaining memory
and the solver's registers. -/
theorem generate {m n bound : ℕ} (x : Data 422)
    (hreg : (x.comap generatorBank).regs = registers m n bound) :
    ∃ y, ExecWithin (OddRAM.wordWidth m n bound) (OddPaddingDescriptors.code.rename generatorBank)
      x y (17 * OddPaddingRAM.count m + 2) ∧
      (∀ i < OddPaddingRAM.count m, y.mem (OddRAM.paddingDesc m n bound + i) =
        OddPaddingRAM.readAddress m (OddRAM.defaultBase m n bound) i) ∧
      (∀ a, a < OddRAM.paddingDesc m n bound ∨ OddRAM.paddedBase m n bound ≤ a → y.mem a = x.mem a) ∧
      (y.comap solverBank).regs = (x.comap solverBank).regs := by
  let lo := OddRAM.paddingDesc m n bound
  let hi := OddRAM.paddedBase m n bound
  let d := OddRAM.defaultBase m n bound
  let w := OddRAM.wordWidth m n bound
  have hr' (i : Fin 12) : (x.comap generatorBank).regs i = registers m n bound i := congrFun hreg i
  have hraw : 24 * (m * m) ≤ d := Odd.RawSolverRAM.colors_below_output m 1 n bound
  have hfit : Fits w (OddRAM.floor m n bound) :=
    (OddRAM.padding_width_fits m n bound).mono (le_max_left ..)
  have hbase : Fits w (d + 24) := hfit.of_le (by change lo ≤ hi + OddPaddingRAM.count m; exact
    (Nat.le_add_right lo (OddPaddingRAM.count m)).trans (Nat.le_add_right hi _))
  have hspace : Fits w (lo + OddPaddingRAM.count m) := hfit.of_le (Nat.le_add_right hi _)
  have hr : OddPaddingDescriptors.Registers (x.comap generatorBank) m d :=
    ⟨hr' 1, hr' 3, hr' 4, hr' 5, hr' 6, hr' 7⟩
  obtain ⟨y, hy, ⟨hmem, hframe⟩, hregs⟩ := ExecWithin.rename_post bank_injective
    (OddPaddingDescriptors.exec (out := lo) (x.comap generatorBank) hr (hr' 0) (hr' 2) hraw hbase hspace)
  refine ⟨y, hy, ?_, hframe, funext fun j => hregs _ (fun i => banks_separate i j)⟩
  intro i hi
  have hli : i < (OddPaddingRAM.addresses m d).length := by rwa [OddPaddingRAM.addresses_length]
  simpa only [Data.comap, OddPaddingRAM.addresses, List.getElem_map, List.getElem_range] using hmem.get i hli

/-- The generator reconstructs the ordinary solver's input state, including
the descriptor region cleared by `prepare`. -/
theorem exec {m n bound : ℕ} (e : Odd.Sticker 1 ≃ Fin n) (rank : EvenWires ≃ Fin letters) (q : Odd.State m) :
    ∃ y, ExecWithin (OddRAM.wordWidth m n bound) (OddPaddingDescriptors.code.rename generatorBank)
      (prepare bound e rank q) y (17 * OddPaddingRAM.count m + 2) ∧
      y.comap solverBank = OddRAM.prepare bound e rank q := by
  let x := prepare bound e rank q
  let p := OddRAM.prepare bound e rank q
  let lo := OddRAM.paddingDesc m n bound
  let hi := OddRAM.paddedBase m n bound
  have hreg : (x.comap generatorBank).regs = registers m n bound :=
    CoreRAM.append_registers_left (registers m n bound) p.regs x.mem
  obtain ⟨y, hy, hwords, hframe, hregs⟩ := generate x hreg
  refine ⟨y, hy, Data.ext (hregs.trans
    (CoreRAM.append_registers_right (registers m n bound) p.regs x.mem)) ?_⟩
  funext a
  by_cases h : lo ≤ a ∧ a < hi
  · let i := a - lo
    have he : lo + i = a := Nat.add_sub_of_le h.1
    have hlt : i < OddPaddingRAM.count m := by
      have hh : a < lo + OddPaddingRAM.count m := h.2
      omega
    have hf : a < OddRAM.floor m n bound := h.2.trans_le (Nat.le_add_right ..)
    change y.mem a = p.mem a
    calc
      _ = y.mem (lo + i) := congrArg y.mem he.symm
      _ = _ := hwords i hlt
      _ = OddRAM.paddingMemory m n bound (Odd.RawSolverRAM.prepare 1 bound e q).mem (lo + i) :=
        (padding_value m n bound _ i hlt).symm
      _ = p.mem a := by
        rw [he]
        exact (CoreRAM.initialMemory_input (raw := hi) (Nat.le_succ m) rank _ hf).symm
  · change y.mem a = p.mem a
    have hf : a < lo ∨ hi ≤ a := by omega
    exact (hframe a hf).trans (ite_eq_right h)

/-- The odd solver can start with an empty padding descriptor region and
still meet the quadratic time and improved move bounds. -/
theorem solve_eventually (ε : ℝ) (hε : 0 < ε) :
    let e := Fintype.equivFin (Odd.Sticker 1)
    let n := Fintype.card (Odd.Sticker 1)
    let bound := Odd.exceptionalConstant
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      let l := OddRAM.layout m n bound
      let q := Odd.execute scramble Odd.solved
      ∃ (y : Data 422) (suffix : List (Move (m + 1))),
        ExecWithin (OddRAM.wordWidth m n bound) code
          (prepare bound e sampleRanking q) y ((OddRAM.timeCoeff bound + 410) * (m + 2) ^ 2) ∧
        OddRAM.wordWidth m n bound ≤ (Odd.RawSolverRAM.constantWords n bound + 3).log2 + CoreRAM.extraWords.log2 +
          2952 * ((m + 2).log2 + 1) + 75 ∧
        Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
        y.regs (solverBank (OddRAM.solveBank CoreRAM.dest)) = l.output + suffix.length ∧
        let z := y.comap solverBank
        let word := OddRAM.decodePrefix m n bound z ++ sampleOddRows (OddRAM.samples m n bound sampleRanking z) ++
          suffix.map Odd.collapseMove
        Odd.execute word q = Odd.solved ∧ (word.length : ℝ) ≤ (3743 / 256 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) := by
  let e := Fintype.equivFin (Odd.Sticker 1)
  let n := Fintype.card (Odd.Sticker 1)
  let bound := Odd.exceptionalConstant
  filter_upwards [odd_raw_quadratic ε hε] with m hm
  intro scramble
  let q := Odd.execute scramble Odd.solved
  let sq := (m + 2) ^ 2
  let cost := OddRAM.timeCoeff bound * sq
  let w := OddRAM.wordWidth m n bound
  obtain ⟨x, hx, hxInit⟩ := exec (bound := bound) e sampleRanking q
  obtain ⟨z, suffix, hz, hwidth, hword, hdest, hsolve⟩ := hm scramble
  have he : ExecWithin w OddRAM.code (x.comap solverBank) z cost := hxInit.symm ▸ hz
  obtain ⟨y, hy, hproj, _⟩ := ExecWithin.rename_post solver_injective
    (Q := fun out => out = z) ⟨z, he, rfl⟩
  have hsetup : 17 * OddPaddingRAM.count m + 2 ≤ 410 * sq := by
    have hs : (m + 1) * (m + 1) ≤ sq := by
      unfold sq
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hp : 1 ≤ sq := pow_pos (by omega : 0 < m + 2) _
    change 17 * (24 * ((m + 1) * (m + 1))) + 2 ≤ _
    omega
  have htotal : 17 * OddPaddingRAM.count m + 2 + cost ≤ (OddRAM.timeCoeff bound + 410) * sq := by
    rw [Nat.add_mul]
    omega
  refine ⟨y, suffix, (hx.seq hy).mono htotal, hwidth, ?_, ?_, ?_⟩
  · have h := congrArg Data.mem hproj
    exact h ▸ hword
  · simpa only [← hproj, Data.comap, Function.comp_apply] using hdest
  · simpa only [hproj] using hsolve

end Rubik.Cube.Slotnet61.OddPaddingSetup
