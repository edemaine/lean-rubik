module

public import Rubik.OddHTMRoutedPhase17SeedProof
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def phase17SeedIndex (block entry : Fin 11) : Fin 121 :=
  ⟨11 * block.val + entry.val, by have := block.isLt; have := entry.isLt; omega⟩

noncomputable def checkStoredPhase17SeedBlock (block : Fin 11) : Bool :=
  (List.finRange 11).all fun i => checkStoredPhase17Seed (phase17SeedIndex block i)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
