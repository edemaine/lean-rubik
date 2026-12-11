module

public import Rubik.FlatFourChoiceOddPrefix
public import Rubik.FlatFourChoiceOddMoveSound
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Solve an encoded odd flat cube with a fixed native program. The
cross adjustment and its moves are computed before final emission. -/

@[expose] public section

namespace Rubik.Flat.Odd.FourChoiceRAM.SolverRAM

open Cslib.WordRAM FourChoice

def adjustBank (i : Fin 22) : Fin 431 := Fin.castLE (by decide) i
def coreBank (i : Fin 159) : Fin 431 := Fin.castLE (by decide) (Fin.natAdd 22 i)
def prefixBank (i : Fin 22) : Fin 431 := Fin.castLE (by decide) (Fin.natAdd 181 i)
def emitBank (i : Fin 228) : Fin 431 := Fin.natAdd 203 i

private theorem adjustBank_inj : Function.Injective adjustBank := Fin.castLE_injective (by decide)
private theorem coreBank_inj : Function.Injective coreBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private theorem prefixBank_inj : Function.Injective prefixBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private theorem emitBank_inj : Function.Injective emitBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

abbrev cursor := emitBank EmitRAM.dest

def copyOut : Code .standard 431 := .op (.copy cursor (prefixBank PrefixRAM.outRegister))

def code : Code .standard 431 :=
  .seq (AdjustRAM.code.rename adjustBank)
    (.seq (CoreRAM.code.rename coreBank)
      (.seq (PrefixRAM.code.rename prefixBank)
        (.seq copyOut (EmitRAM.code.rename emitBank))))

structure Layout (m u : ℕ) where
  adjust : AdjustRAM.Layout
  routes : CoreRAM.Layout m u
  cross : PrefixRAM.Layout
  prefixHeader : Bool → ℕ
  output : ℕ
  movesAt : ℕ → EmitRAM.Layout

def InputFrame (m : ℕ) (l : AdjustRAM.Layout) (a : ℕ) : Prop :=
  a < l.output ∨ l.output + m * m ≤ a

def adjusted {m : ℕ} (l : AdjustRAM.Layout) (q : State m) (u : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i j : Fin m, mem (l.output + i.val * m + j.val) = RowFlagsRAM.encodeOrbit (fourChoiceInput q u i j)

structure Input {m u : ℕ} (l : Layout m u) (W : ℕ) (q : State m) (hu : 0 < u) (x : Data 431) : Prop where
  adjust : AdjustRAM.Input W u l.adjust q (x.comap adjustBank)
  route : ∀ y : Data 159, y.regs = (x.comap coreBank).regs →
    adjusted l.adjust q u y.mem →
    (∀ a, InputFrame m l.adjust a → y.mem a = x.mem a) →
    CoreRAM.Input l.routes W (fourChoiceInput q u) hu y
  prefixReady : ∀ y : Data 22, y.regs = (x.comap prefixBank).regs →
    (∀ a < l.routes.prep.picks, InputFrame m l.adjust a → y.mem a = x.mem a) →
    PrefixRAM.Input l.cross W u l.output l.prefixHeader q y
  picksBelow : l.routes.prep.picks + m ≤ l.output
  planesBelow : ∀ p c, ∀ i j : Fin m, Rubik.Flat.Ternary.PlanesRAM.slot l.routes.planes (p, c) i j < l.output
  moveOut : (l.movesAt (l.output + (PrefixRAM.word q u).length)).output =
    l.output + (PrefixRAM.word q u).length
  moveScratch : (l.movesAt (l.output + (PrefixRAM.word q u).length)).scratch + 2 * m ≤ l.output
  moves : ∀ y : Data 228,
    (∀ i, i ≠ EmitRAM.dest → y.regs i = (x.comap emitBank).regs i) →
    y.regs EmitRAM.dest = l.output + (PrefixRAM.word q u).length →
    (∀ a < l.routes.prep.picks, InputFrame m l.adjust a → y.mem a = x.mem a) →
    CoreRAM.Picks (u := u) (fourChoiceInput q u) l.routes.prep.picks y.mem →
    CoreRAM.ReadyPlanes (fourChoiceInput q u) hu l.routes.planes y.mem →
    EmitRAM.Input (l.movesAt (l.output + (PrefixRAM.word q u).length)) W (fourChoiceInput q u) hu y

private theorem real_solution {m u : ℕ} (q : State m) (hm : 0 < m) (hu : 0 < u) (hu64 : 64 ≤ u)
    (hv : ∀ i j, valid (fourChoiceInput q u i j) = true) :
    execute (PrefixRAM.word q u ++ (EmitRAM.moveWord (fourChoiceInput q u) hm hu).map liftMove) q =
      (fun _ _ => false) := by
  rw [execute_append, PrefixRAM.word_effect]
  have h := execute_lift_emitted q hm hu hu64 hv
  simpa only [fourChoiceLift, execute_append] using h

private theorem real_length {m u : ℕ} (q : State m) (hm : 0 < m) (hu : 0 < u) (hu64 : 64 ≤ u)
    (hv : ∀ i j, valid (fourChoiceInput q u i j) = true) :
    (((PrefixRAM.word q u ++ (EmitRAM.moveWord (fourChoiceInput q u) hm hu).map liftMove).length : ℕ) : ℝ) ≤
      6 * (m : ℝ) + 1 + budget m u := by
  have hp : ((PrefixRAM.word q u).length : ℝ) ≤ 6 * (m : ℝ) + 1 := by
    exact_mod_cast PrefixRAM.word_length q u
  simpa only [List.length_append, Nat.cast_add, List.length_map] using
    add_le_add hp (EmitRAM.moveWord_length (fourChoiceInput q u) hm hu hu64 hv)


/-- With the dimension-dependent headers and fixed tables installed,
the odd solver charges the central-cross work and the three main passes. -/
theorem exec {m u W : ℕ} (l : Layout m u) (q : State m) (x : Data 431)
    (hu : 0 < u) (h : Input l W q hu x) (hm : 0 < m) (hu64 : 64 ≤ u)
    (hw : wide u ≤ m) (hb : m.log2 + 1 ≤ 2 * dense u)
    (hv : ∀ i j, valid (fourChoiceInput q u i j) = true) :
    ∃ y word, ExecWithin W code x y (16222 * m ^ 2 + 174) ∧
      y.regs cursor = l.output + word.length ∧
      Block.HoldsList l.output (word.map PrefixRAM.encodeMove) y.mem ∧
      execute word q = (fun _ _ => false) ∧ (word.length : ℝ) ≤ 6 * (m : ℝ) + 1 + budget m u := by
  obtain ⟨a, ha, ⟨haRaw, haMem⟩, haReg⟩ := ExecWithin.rename_post adjustBank_inj
    (AdjustRAM.exec_adjust l.adjust q (x.comap adjustBank) h.adjust hm)
  have haKeep (r : Fin 431) (hr : 22 ≤ r.val) : a.regs r = x.regs r := haReg _ (fun j he => by
    have hv := congrArg Fin.val he
    change j.val = r.val at hv
    omega)
  have haCore : (a.comap coreBank).regs = (x.comap coreBank).regs := funext fun i =>
    haKeep _ (show 22 ≤ 22 + i.val by omega)
  obtain ⟨b, hbRun, ⟨hbPicks, hbPlanes, hbMem⟩, hbReg⟩ := ExecWithin.rename_post coreBank_inj
    (CoreRAM.exec l.routes (fourChoiceInput q u) (a.comap coreBank) hu
      (h.route _ haCore haRaw haMem) hm hu64 hw)
  have hbKeep (r : Fin 431) (hr : 181 ≤ r.val) : b.regs r = x.regs r := by
    rw [hbReg _ (fun j he => by have hv := congrArg Fin.val he; change 22 + j.val = r.val at hv; omega)]
    exact haKeep _ (by omega)
  have hbRead (p : ℕ) (hp : p < l.routes.prep.picks) (hq : InputFrame m l.adjust p) :
      b.mem p = x.mem p := (hbMem p hp).trans (haMem p hq)
  have hbPrefix : (b.comap prefixBank).regs = (x.comap prefixBank).regs := funext fun i =>
    hbKeep _ (show 181 ≤ 181 + i.val by omega)
  obtain ⟨d, hd, ⟨hdDest, hdWord, hdMem⟩, hdReg⟩ := ExecWithin.rename_post prefixBank_inj
    (PrefixRAM.exec l.cross l.prefixHeader q (b.comap prefixBank) (h.prefixReady _ hbPrefix hbRead) hm)
  let p := l.output + (PrefixRAM.word q u).length
  let t := d.set cursor p
  have ht : ExecWithin W copyOut d t 1 := by
    unfold copyOut
    simpa only [t, p, show d.regs (prefixBank PrefixRAM.outRegister) = p from hdDest] using
      (ExecWithin.copy (B := .standard) (w := W) (x := d) (d := cursor) (s := prefixBank PrefixRAM.outRegister))
  have htEmit (i : Fin 228) (hi : i ≠ EmitRAM.dest) :
      (t.comap emitBank).regs i = (x.comap emitBank).regs i := by
    change t.regs (emitBank i) = x.regs (emitBank i)
    rw [show t.regs (emitBank i) = d.regs (emitBank i) from Data.set_regs_of_ne
      (fun he => hi (emitBank_inj he)) _, hdReg _ (fun j he => by
      have hv := congrArg Fin.val he
      change 181 + j.val = 203 + i.val at hv
      omega)]
    exact hbKeep _ (show 181 ≤ 203 + i.val by omega)
  have htRead (s : ℕ) (hs : s < l.routes.prep.picks) (hframe : InputFrame m l.adjust s) :
      t.mem s = x.mem s := by
    have h := h.picksBelow
    exact (hdMem s (by omega)).trans (hbRead s hs hframe)
  have htPicks : CoreRAM.Picks (u := u) (fourChoiceInput q u) l.routes.prep.picks t.mem :=
    fun i => (hdMem _ ((Nat.add_lt_add_left i.isLt _).trans_le h.picksBelow)).trans (hbPicks i)
  have htPlanes : CoreRAM.ReadyPlanes (fourChoiceInput q u) hu l.routes.planes t.mem :=
    fun s i j c => (hdMem _ (h.planesBelow s c i j)).trans (hbPlanes s i j c)
  have htOut : (t.comap emitBank).regs EmitRAM.dest = p := Data.set_regs_self d cursor p
  have htInputs := h.moves (t.comap emitBank) htEmit htOut htRead htPicks htPlanes
  have hfirst : l.output ≤ (l.movesAt p).output := by
    rw [h.moveOut]
    exact Nat.le_add_right ..
  obtain ⟨y, hy, ⟨hyOut, hyWord, hyMem⟩, _⟩ := ExecWithin.rename_post emitBank_inj
    (EmitRAM.exec_from (l.movesAt p) (fourChoiceInput q u) (t.comap emitBank)
      hu htInputs hm hw hb h.moveScratch hfirst)
  let v := EmitRAM.moveWord (fourChoiceInput q u) hm hu
  have hyPacked : Block.HoldsList p (v.map GroupedRAM.encodeMove) y.mem := by
    simpa only [h.moveOut, Data.comap_mem, p] using hyWord
  have hprefix : Block.HoldsList l.output ((PrefixRAM.word q u).map PrefixRAM.encodeMove) y.mem := by
    apply hdWord.frame
    intro addr low high
    apply hyMem addr
    exact .inr ⟨low, by rw [h.moveOut]; simpa only [List.length_map] using high⟩
  refine ⟨y, PrefixRAM.word q u ++ v.map liftMove, ?_, ?_, ?_,
    real_solution q hm hu hu64 hv, real_length q hm hu hu64 hv⟩
  · have hbound : m ≤ m ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hm
    exact (ha.seq (hbRun.seq (hd.seq (ht.seq hy)))).mono (by omega)
  · simpa only [Data.comap_regs, h.moveOut, List.length_append, List.length_map, Nat.add_assoc, p, v] using hyOut
  · rw [List.map_append, List.map_map]
    simp only [Function.comp_def, PrefixRAM.encode_lift]
    exact hprefix.append (by simpa only [List.length_map, p] using hyPacked)

end Rubik.Flat.Odd.FourChoiceRAM.SolverRAM
