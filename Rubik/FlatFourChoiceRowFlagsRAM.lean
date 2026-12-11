module

public import Rubik.FlatTernaryRowFlagsRAM
public import Rubik.FlatFourChoiceRowSelection
public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Materialize a candidate's request-size flags from an encoded row using a
sixteen-entry table. The same lookup loop also serves the local orbit actions. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RowFlagsRAM

export Rubik.Flat.Ternary.RowFlagsRAM (encodeOrbit decodeOrbit encodeOrbit_lt decode_encode index limit source target table one Registers code exec)

open Cslib.WordRAM

/-- Table entries for the indicated strip parities, candidate and monitored request class. -/
def flag (wideParity denseParity : Bool) (candidate : Fin 12) (kind : Fin 3) (word : ℕ) : ℕ :=
  (decide (counted kind (allowed wideParity denseParity (Sparse.sample candidate (decodeOrbit word))).card)).toNat

theorem flag_encode {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (i j : Fin m)
    (candidate : Fin 12) (kind : Fin 3) :
    flag (Conjugated.parity (i.val / wide u)) (Conjugated.parity (i.val / dense u))
        candidate kind (encodeOrbit (q i j)) =
      (RowSelection.test q u i candidate (j, kind)).toNat := by
  simp [flag, RowSelection.test]

end Rubik.Flat.FourChoice.RowFlagsRAM
