module

public import Rubik.OddHTMRoutedPhaseTraceTwelvePartA
public import Rubik.OddHTMRoutedPhaseTraceTwelvePartB
public import Rubik.OddHTMRoutedPhaseTraceTwelvePartC

/-! Saved trace for the radius-12 layer of the corner-zero certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def twelfthLayer : Fin 40320 → Nat :=
  (chooseBatch 13983 (savedLayer (twelfthRows0.map IndexedRow.asRow)) (chooseBatch 27668 (savedLayer (twelfthRows1.map IndexedRow.asRow)) (savedLayer (twelfthRows2.map IndexedRow.asRow))))

theorem twelfthLayer_sound : ∀ c, RowSound 12 c (twelfthLayer c) :=
  (chooseBatch_sound twelfthRows0_sound (chooseBatch_sound twelfthRows1_sound twelfthRows2_sound))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
