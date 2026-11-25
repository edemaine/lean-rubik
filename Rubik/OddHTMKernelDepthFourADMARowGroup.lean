module

public import Rubik.OddHTMKernelDepthFourADMARows
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def depthFourADMARowGroup (b : Fin 126) (j : Fin 5) : Fin 630 :=
  ⟨5 * b.val + j.val, by have := b.isLt; have := j.isLt; omega⟩

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
