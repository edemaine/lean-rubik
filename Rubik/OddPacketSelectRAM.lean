module

public import Rubik.OddPreprocessReplay
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Select the odd reference packets and translate their ordinary effects
to the identifiers expected by the center replay pass. -/

@[expose] public section

namespace Rubik.Cube.Odd.PacketSelectRAM

open Cslib.WordRAM

def selectBank (i : Fin 18) : Fin 31 := Fin.castLE (by decide) i

def lookupBank (i : Fin 10) : Fin 31 := ⟨18 + i.val, by have := i.isLt; omega⟩

private theorem selectBank_injective : Function.Injective selectBank :=
  Fin.castLE_injective (by decide)

private theorem lookupBank_injective : Function.Injective lookupBank := by
  intro a b h
  have eq := congrArg Fin.val h
  change 18 + a.val = 18 + b.val at eq
  exact Fin.ext (by omega)

private theorem select_ne_lookup (a : Fin 18) (b : Fin 10) : selectBank a ≠ lookupBank b := by
  intro h
  have eq := congrArg Fin.val h
  change a.val = 18 + b.val at eq
  have := a.isLt
  omega

abbrev winner : Fin 31 := selectBank PreprocessSelectRAM.winner
abbrev commonKey : Fin 31 := 28
abbrev commonTag : Fin 31 := 29
abbrev commonAddr : Fin 31 := 30

def localCount (bound : Nat) : Nat := (PreprocessTable.referenceWords bound).length + 1

def translationEntry (bound key : Nat) : Nat :=
  if key < localCount bound then PreprocessReplay.evenLocalID bound key
  else PreprocessReplay.evenCommonID bound (key - localCount bound)

def recordCommon : Code .standard 31 := ram[
  commonKey ← winner + commonTag;
  *commonAddr ← commonKey ]

def code : Code .standard 31 := .seq (PreprocessSelectRAM.code.rename selectBank)
  (.seq recordCommon (PreprocessLookupRAM.code.rename lookupBank))

def Result {m : Nat} (s : PreprocessSelectRAM.Layout) (t : PreprocessLookupRAM.Layout)
    (bound : Nat) (q : State m) (x y : Data 31) : Prop :=
  let i := y.regs winner
  let common := PreprocessTable.commonPacket bound i
  let packets := fun j : Fin m => PreprocessTable.localPacket bound (y.mem (s.dest + j.val))
  i < s.count ∧ common.length ≤ bound ∧ (∀ u ∈ common, scope u = none) ∧
  (∀ j, (packets j).length ≤ bound ∧ refPrepCheck (eval permutation common) (refColors j.succ q) (packets j)) ∧
  y.mem t.dest = PreprocessReplay.evenCommonID bound i ∧
  (∀ j : Fin m, y.mem (t.dest + 1 + j.val) = PreprocessReplay.evenLocalID bound (y.mem (s.dest + j.val))) ∧
  ∀ a, (a < t.keys ∨ t.keys + t.count ≤ a) → (a < t.dest ∨ t.dest + t.count ≤ a) → y.mem a = x.mem a

set_option maxHeartbeats 900000 in
/-- One selector execution leaves the odd packet identifiers and their
even projections in separate contiguous regions. -/
theorem exec {W n m bound : Nat} (e : Sticker 1 ≃ Fin n)
    (s : PreprocessSelectRAM.Layout) (t : PreprocessLookupRAM.Layout)
    (scramble : List (Move m)) (x : Data 31)
    (hr : PreprocessSelectRAM.Registers s (x.comap selectBank))
    (sc : (x.comap selectBank).regs PreprocessSelectRAM.candidate = 0)
    (sw : (x.comap selectBank).regs PreprocessSelectRAM.winner = s.count)
    (sr : s.count = (PreprocessTable.commonWords bound).length)
    (ss : s.tableSize = 6 ^ n) (sd : s.depthCount = m)
    (sk : s.keys + s.depthCount ≤ s.dest) (st : s.table + s.count * s.tableSize ≤ s.dest)
    (sf : Fits W (s.dest + s.depthCount)) (scf : Fits W s.count)
    (hb : exceptionalConstant ≤ bound)
    (raw : ∀ j : Fin m, x.mem (s.keys + j.val) =
      PreprocessTable.colorKey e (refColors j.succ (execute scramble solved)))
    (tasks : ∀ i < s.count, ∀ key < 6 ^ n,
      x.mem (s.table + i * s.tableSize + key) = PreprocessTable.entry e bound i key)
    (tr : PreprocessLookupRAM.Registers t (x.comap lookupBank))
    (tc : (x.comap lookupBank).regs PreprocessLookupRAM.cursor = 0)
    (tl : (x.comap lookupBank).regs PreprocessLookupRAM.live = 1)
    (td : t.count = m + 1) (tk : t.keys + 1 = s.dest)
    (ts : t.tableSize = localCount bound + s.count)
    (tt : s.dest + m ≤ t.table) (tspace : t.table + t.tableSize ≤ t.dest)
    (tf : Fits W (t.dest + t.count))
    (ta : x.regs commonAddr = t.keys) (tag : x.regs commonTag = localCount bound)
    (translations : ∀ key < t.tableSize, x.mem (t.table + key) = translationEntry bound key) :
    ∃ y, ExecWithin W code x y (s.count * (12 * m + 17) + 24 * m + 30) ∧
      Result s t bound (execute scramble solved) x y := by
  obtain ⟨u, runSelect, ⟨papers, chosen, ods, frameSelect⟩, regsSelect⟩ :=
    ExecWithin.rename_post selectBank_injective
      (PreprocessTable.exec e s (x.comap selectBank) hr sc sw sr ss sd sk st sf scf
        scramble hb raw tasks)
  dsimp only [Data.comap, Function.comp_apply] at papers chosen ods frameSelect
  let i := u.regs winner
  let key := localCount bound + i
  have keyRange : key < t.tableSize := by rw [ts]; exact Nat.add_lt_add_left chosen _
  have outside (a : Fin 18) (r : Fin 31) (hr : 18 ≤ r.val) : selectBank a ≠ r := by
    intro h
    have eq := congrArg Fin.val h
    change a.val = r.val at eq
    have := a.isLt
    omega
  have addrEq : u.regs commonAddr = t.keys :=
    (regsSelect _ (fun a => outside a commonAddr (by decide))).trans ta
  have tagEq : u.regs commonTag = localCount bound :=
    (regsSelect _ (fun a => outside a commonTag (by decide))).trans tag
  have keyFits : Fits W key := tf.of_le (by omega)
  let v := (u.set commonKey key).write t.keys key
  have record : ExecWithin W recordCommon u v 2 := by
    unfold recordCommon
    ram_eval [v, addrEq, tagEq, key, i, keyFits, Nat.add_comm]
  have lookupRegs (r : Fin 10) : (v.comap lookupBank).regs r = (x.comap lookupBank).regs r := by
    have distinct : lookupBank r ≠ commonKey := by
      intro h
      have eq := congrArg Fin.val h
      change 18 + r.val = 28 at eq
      have := r.isLt
      omega
    change (Function.update u.regs commonKey key) (lookupBank r) = _
    rw [Function.update_of_ne distinct]
    exact regsSelect _ fun a => select_ne_lookup a r
  have readyLookup : PreprocessLookupRAM.Registers t (v.comap lookupBank) := by
    obtain ⟨a, b, c, d, f, g⟩ := tr
    exact ⟨(lookupRegs _).trans a, (lookupRegs _).trans b, (lookupRegs _).trans c,
      (lookupRegs _).trans d, (lookupRegs _).trans f, (lookupRegs _).trans g⟩
  have frameRecord (a : Nat) (ha : a ≠ t.keys) : v.mem a = u.mem a := by
    simp [v, Data.write, Function.update_of_ne ha, Data.set]
  have keyAtZero : v.mem (t.keys + 0) = key := by simp [v, Data.write, Data.set]
  have keyAtSucc (j : Nat) : v.mem (t.keys + (j + 1)) = u.mem (s.dest + j) := by
    rw [frameRecord _ (by omega), show t.keys + (j + 1) = s.dest + j by omega]
  have validKeys (j : Nat) (hj : j < t.count) : v.mem (t.keys + j) < t.tableSize := by
    cases j with
    | zero => rw [keyAtZero]; exact keyRange
    | succ j =>
      rw [keyAtSucc, ts]
      have vj : u.mem (s.dest + j) ≤ (PreprocessTable.referenceWords bound).length :=
        (ods ⟨j, by omega⟩).2
      unfold localCount
      omega
  have lookupTable (j : Nat) (hj : j < t.tableSize) : v.mem (t.table + j) = translationEntry bound j := by
    rw [frameRecord _ (by omega), frameSelect _ (Or.inr (by omega))]
    exact translations j hj
  obtain ⟨y, runLookup, ⟨_, results, frameLookup⟩, regsLookup⟩ :=
    ExecWithin.rename_post lookupBank_injective
      (PreprocessLookupRAM.exec t (v.comap lookupBank) readyLookup
        ((lookupRegs _).trans tc) ((lookupRegs _).trans tl) (by omega) tspace tf validKeys)
  dsimp only [Data.comap] at results frameLookup
  have winnerSame : y.regs winner = i := by
    rw [regsLookup _ (fun a => (select_ne_lookup _ a).symm)]
    simp [v, i, Data.write, Data.set, Function.update_of_ne (by decide : winner ≠ commonKey)]
  have packetSame (j : Fin m) : y.mem (s.dest + j.val) = u.mem (s.dest + j.val) := by
    have low : s.dest + j.val < t.dest := by have := j.isLt; omega
    have different : s.dest + j.val ≠ t.keys := by omega
    rw [frameLookup _ (Or.inl low), frameRecord _ different]
  have translated (j : Nat) (hj : j < t.count) :
      y.mem (t.dest + j) = translationEntry bound (v.mem (t.keys + j)) := by
    have eq := results j hj
    change y.mem (t.dest + j) = v.mem (t.table + v.mem (t.keys + j)) at eq
    exact eq.trans (lookupTable _ (validKeys j hj))
  refine ⟨y, (runSelect.seq (record.seq runLookup)).mono (by rw [td]; omega), ?_⟩
  dsimp only [Result]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [winnerSame] using chosen
  · simpa only [winnerSame] using papers.1
  · simpa only [winnerSame] using papers.2.1
  · intro j
    simpa only [winnerSame, packetSame] using papers.2.2 j
  · have h := translated 0 (by omega)
    rw [Nat.add_zero, keyAtZero, translationEntry, ite_eq_right (by dsimp [key]; omega)] at h
    simpa [winnerSame, key] using h
  · intro j
    have h := translated (j.val + 1) (by have := j.isLt; omega)
    have low : u.mem (s.dest + j.val) < localCount bound := Nat.lt_succ_of_le (ods j).2
    rw [keyAtSucc, translationEntry, ite_eq_left low] at h
    simpa only [packetSame, Nat.add_assoc, Nat.add_comm 1 j.val] using h
  · intro a hkeys houtput
    rw [frameLookup _ houtput, frameRecord _ (by rcases hkeys with h | h <;> omega)]
    apply frameSelect
    rcases hkeys with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

end Rubik.Cube.Odd.PacketSelectRAM
