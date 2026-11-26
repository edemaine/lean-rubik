module

public import Rubik.OddHTMKernelAxialSelectionClosureData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def checkOrbitRouteGroup (g : Fin 3) (group : Fin 8) : Bool :=
  (List.finRange 8).all fun offset =>
    checkOrbitRouteSlice orbitClosureRoute g ⟨8 * group.val + offset.val, by have := group.isLt; have := offset.isLt; omega⟩

def checkOrbitRowsGroup (group : Fin 32) : Bool :=
  (List.finRange 16).all fun offset =>
    let index := 16 * group.val + offset.val
    if fits : index < 495 then checkSavedOrbitRow ⟨index, fits⟩ else true

end Rubik.Cube.Odd.HTM.KernelCover
