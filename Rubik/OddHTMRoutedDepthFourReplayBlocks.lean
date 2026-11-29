module

public import Rubik.OddHTMRoutedDepthFourCoverage
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def depthFourSeedIndex (block : Fin 12) (i : Fin 10) : Fin 120 :=
  ⟨10 * block.val + i.val, by have := block.isLt; have := i.isLt; omega⟩

def depthFourPartialIndexInBlock (block : Fin 12) (i : Fin 6) : Fin 72 :=
  ⟨6 * block.val + i.val, by have := block.isLt; have := i.isLt; omega⟩

noncomputable def checkDepthFourSeedBlock (b : Fin 12) : Bool :=
  (List.finRange 10).all fun i => checkDepthFourSeed (depthFourSeedIndex b i)

noncomputable def checkDepthFourPartialBlock (b : Fin 12) : Bool :=
  (List.finRange 6).all fun i => checkCosetRow 0 (depthFourPartialProbes (depthFourPartialIndexInBlock b i))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
