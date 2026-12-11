module

public import Rubik.FlatTernaryCandidateRAM
public import Rubik.FlatFourChoiceRowFlagsRAM
public import Rubik.FlatTernaryScoreRAM
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Score a row preparation directly from the encoded row and its current
column counters, using a fixed flag table and the computed tail table. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.CandidateRAM

export Rubik.Flat.Ternary.CandidateRAM (code contribution total exec)

open Cslib.WordRAM

theorem total_spec {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ)
    (i : Fin m) (a : Fin 12) (k : Fin 3) (t : ℕ)
    (c : Fin m × Fin 3 → ℕ) (l : Rubik.Flat.Ternary.ScoreRAM.Layout) (src tbl : ℕ) (mem : ℕ → ℕ)
    (hcols : l.columns = m) (hcap : l.cap = cap k u)
    (hraw : ∀ j : Fin m, mem (src + j.val) = RowFlagsRAM.encodeOrbit (q i j))
    (hcounts : ∀ j : Fin m, mem (l.counters + j.val) = c (j, k))
    (hflags : ∀ word < 16, mem (tbl + word) =
      RowFlagsRAM.flag (Conjugated.parity (i.val / wide u)) (Conjugated.parity (i.val / dense u))
        a k word) :
    total l (RowSelection.yes k) t src tbl mem =
      ∑ j : Fin m, Rubik.Flat.Ternary.TailChoice.ways (RowSelection.yes k) (cap k u) t
        (Rubik.Flat.Ternary.TailChoice.advance (RowSelection.test q u i) c a (j, k)) := by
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
  unfold f contribution Rubik.Flat.Ternary.TailChoice.advance
  rw [hcap, hraw, hcounts, hflags _ (RowFlagsRAM.encodeOrbit_lt _), RowFlagsRAM.flag_encode]
  cases RowSelection.test q u i a (j, k) <;> rfl

end Rubik.Flat.FourChoice.CandidateRAM
