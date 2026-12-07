module

public import Rubik.FlatTernaryRowFlagsRAM
public import Rubik.FlatTernaryScoreRAM
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Score a row preparation directly from the encoded row and its current
column counters, using a fixed flag table and the computed tail table. -/

@[expose] public section

namespace Rubik.Flat.Ternary.CandidateRAM

open Cslib.WordRAM

def flagsBank (i : Fin 9) : Fin 21 := Fin.castLE (by decide) i
def scoreBank (i : Fin 12) : Fin 21 := Fin.natAdd 9 i

private theorem flagsBank_injective : Function.Injective flagsBank := Fin.castLE_injective (by decide)

private theorem scoreBank_injective : Function.Injective scoreBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem banks_disjoint (i : Fin 9) (j : Fin 12) : flagsBank i ≠ scoreBank j := by
  intro h
  have ht := congrArg Fin.val h
  change i.val = 9 + j.val at ht
  omega

abbrev output := scoreBank ScoreRAM.output

def code : Code .standard 21 :=
  .seq (RowFlagsRAM.code.rename flagsBank) (ScoreRAM.code.rename scoreBank)

def contribution (l : ScoreRAM.Layout) (yes t : ℕ) (src table : ℕ) (mem : ℕ → ℕ) (j : ℕ) : ℕ :=
  TailChoice.ways yes l.cap t (mem (l.counters + j) + mem (table + mem (src + j)))

def total (l : ScoreRAM.Layout) (yes t : ℕ) (src table : ℕ) (mem : ℕ → ℕ) : ℕ :=
  ((List.range l.columns).map (contribution l yes t src table mem)).sum

theorem exec {W yes t bound src table : ℕ} (l : ScoreRAM.Layout) (x : Data 21)
    (hf : RowFlagsRAM.Registers (x.comap flagsBank) l.columns src l.increments table)
    (hs : ScoreRAM.Registers l (x.comap scoreBank))
    (hfi : (x.comap flagsBank).regs RowFlagsRAM.index = 0)
    (hsi : (x.comap scoreBank).regs ScoreRAM.index = 0) (hso : x.regs output = 0)
    (hsrc : src + l.columns ≤ l.increments) (hflags : table + 16 ≤ l.increments)
    (hcounts : l.counters + l.columns ≤ l.increments) (htail : l.tailRow + l.cap + 1 < l.increments)
    (hspace : Fits W (l.increments + l.columns))
    (hsum : Fits W (l.columns * 12 ^ t)) (hcount : Fits W (bound + 1))
    (hy : yes ≤ 12)
    (hcolor : ∀ j < l.columns, x.mem (src + j) < 16)
    (hflagWord : ∀ q < 16, x.mem (table + q) ≤ 1)
    (hcountWord : ∀ j < l.columns, x.mem (l.counters + j) ≤ bound)
    (htable : ∀ c ≤ l.cap + 1, x.mem (l.tailRow + c) = TailChoice.ways yes l.cap t c) :
    ∃ y, ExecWithin W code x y (23 * l.columns + 4) ∧
      y.regs output = total l yes t src table x.mem ∧
      ∀ p, ¬(l.increments ≤ p ∧ p < l.increments + l.columns) → y.mem p = x.mem p := by
  obtain ⟨a, ha, ⟨_, hbits, hframe⟩, hreg⟩ := ExecWithin.rename_post flagsBank_injective
    (RowFlagsRAM.exec (x.comap flagsBank) hf hfi hsrc hflags hspace hcolor)
  change (∀ p, ¬(l.increments ≤ p ∧ p < l.increments + l.columns) → a.mem p = x.mem p) at hframe
  change (∀ j < l.columns, a.mem (l.increments + j) = x.mem (table + x.mem (src + j))) at hbits
  have hregs : (a.comap scoreBank).regs = (x.comap scoreBank).regs := by
    funext i
    exact hreg (scoreBank i) (fun j => banks_disjoint j i)
  have har : ScoreRAM.Registers l (a.comap scoreBank) := by
    cases hs
    exact ⟨by rwa [hregs], by rwa [hregs], by rwa [hregs],
      by rwa [hregs], by rwa [hregs], by rwa [hregs]⟩
  have hai : (a.comap scoreBank).regs ScoreRAM.index = 0 := congrFun hregs _ |>.trans hsi
  have hao : (a.comap scoreBank).regs ScoreRAM.output = 0 := congrFun hregs _ |>.trans hso
  have hct : Fits W (l.counters + l.columns) := hspace.of_le (by omega)
  have htailFit : Fits W (l.tailRow + l.cap + 1) := hspace.of_le (by omega)
  have hctWord (j : ℕ) (hj : j < l.columns) : (a.comap scoreBank).mem (l.counters + j) ≤ bound := by
    change a.mem (l.counters + j) ≤ bound
    rw [hframe _ (by omega)]
    exact hcountWord j hj
  have htb (c : ℕ) (hc : c ≤ l.cap + 1) :
      (a.comap scoreBank).mem (l.tailRow + c) = TailChoice.ways yes l.cap t c := by
    change a.mem (l.tailRow + c) = _
    rw [hframe _ (by omega)]
    exact htable c hc
  have hbf (j : ℕ) (hj : j < l.columns) : (a.comap scoreBank).mem (l.increments + j) ≤ 1 := by
    exact (hbits j hj).trans_le (hflagWord _ (hcolor j hj))
  obtain ⟨y, hb, ⟨_, hbout, hbm⟩, _⟩ := ExecWithin.rename_post scoreBank_injective
    (ScoreRAM.exec l (a.comap scoreBank) har hai hao hy hct hspace htailFit hsum hcount hctWord hbf htb)
  have heq : ScoreRAM.score l yes t (a.comap scoreBank).mem l.columns = total l yes t src table x.mem := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    unfold ScoreRAM.contribution contribution
    change TailChoice.ways yes l.cap t (a.mem (l.counters + j) + a.mem (l.increments + j)) = _
    rw [hframe (l.counters + j) (by omega)]
    exact congrArg (fun b => TailChoice.ways yes l.cap t (x.mem (l.counters + j) + b)) (hbits j hj')
  refine ⟨y, (ha.seq hb).mono (by omega), hbout.trans heq, ?_⟩
  intro p hp
  exact (congrFun hbm p).trans (hframe p hp)


/-- The charged scan computes the part of the conditional expectation
for one of the three request sizes. -/
theorem total_spec {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ)
    (i : Fin m) (a : Fin 12) (k : Fin 3) (t : ℕ)
    (c : Fin m × Fin 3 → ℕ) (l : ScoreRAM.Layout) (src tbl : ℕ) (mem : ℕ → ℕ)
    (hcols : l.columns = m) (hcap : l.cap = cap k u)
    (hraw : ∀ j : Fin m, mem (src + j.val) = RowFlagsRAM.encodeOrbit (q i j))
    (hcounts : ∀ j : Fin m, mem (l.counters + j.val) = c (j, k))
    (hflags : ∀ word < 16, mem (tbl + word) =
      RowFlagsRAM.flag (Conjugated.parity (i.val / wide u)) (Conjugated.parity (i.val / dense u))
        a k word) :
    total l (RowSelection.yes k) t src tbl mem =
      ∑ j : Fin m, TailChoice.ways (RowSelection.yes k) (cap k u) t
        (TailChoice.advance (RowSelection.test q u i) c a (j, k)) := by
  let f := contribution l (RowSelection.yes k) t src tbl mem
  have he : (List.range m).map f = List.ofFn (fun j : Fin m => f j.val) := by
    apply List.ext_getElem
    · simp
    · intro j _ _
      simp
  unfold total
  rw [hcols, he, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  unfold f contribution TailChoice.advance
  rw [hcap, hraw, hcounts, hflags _ (RowFlagsRAM.encodeOrbit_lt _), RowFlagsRAM.flag_encode]
  cases RowSelection.test q u i a (j, k) <;> rfl

end Rubik.Flat.Ternary.CandidateRAM
