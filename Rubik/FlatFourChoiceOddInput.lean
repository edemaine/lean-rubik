module

public import Rubik.FlatFourChoiceOdd
import all Rubik.FlatOdd
public import Rubik.FlatTernaryOddInput
import all Rubik.FlatTernaryOddInput
import Mathlib.Tactic

/-! Express the odd board's adjusted interior as a local lookup on the
raw orbit, its four cross flags, and the wide-strip parity. -/

@[expose] public section

namespace Rubik.Flat.Odd.FourChoiceRAM

open Finset FourChoice

export Rubik.Flat.Odd (crossRowFlag crossColFlag applyRows applyCols adjustOrbit)

theorem fourChoiceInput_orbit {m : ℕ} (q : State m) (u : ℕ) (i j : Fin m) :
    fourChoiceInput q u i j =
      adjustOrbit (inner q i j) (crossRowFlag q i) (crossColFlag q j)
        (Conjugated.parity (i.val / wide u)) := by
  unfold fourChoiceInput fourChoiceShift adjustOrbit
  rw [execute_lift]
  simp only [Flat.execute_append, execute_rowWord, execute_colWord, oddRows, mem_univ, mem_filter, true_and,
    ite_true, Rubik.Flat.Odd.crossPrep_orbit]

end Rubik.Flat.Odd.FourChoiceRAM
