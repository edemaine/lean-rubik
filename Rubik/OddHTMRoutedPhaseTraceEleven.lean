module

public import Rubik.OddHTMRoutedPhaseTraceElevenPartA
public import Rubik.OddHTMRoutedPhaseTraceElevenPartB
public import Rubik.OddHTMRoutedPhaseTraceElevenPartC
public import Rubik.OddHTMRoutedPhaseTraceElevenPartD
public import Rubik.OddHTMRoutedPhaseTraceElevenPartE
public import Rubik.OddHTMRoutedPhaseTraceElevenPartF
public import Rubik.OddHTMRoutedPhaseTraceElevenPartG
public import Rubik.OddHTMRoutedPhaseTraceElevenPartH

/-! Saved trace for the radius-11 layer of the corner-zero certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def eleventhLayer : Fin 40320 → Nat :=
  (chooseBatch 19662 (chooseBatch 8143 (chooseBatch 2466 (savedLayer (eleventhRows0.map IndexedRow.asRow)) (savedLayer (eleventhRows1.map IndexedRow.asRow))) (chooseBatch 11733 (savedLayer (eleventhRows2.map IndexedRow.asRow)) (chooseBatch 15786 (savedLayer (eleventhRows3.map IndexedRow.asRow)) (savedLayer (eleventhRows4.map IndexedRow.asRow))))) (chooseBatch 27913 (chooseBatch 23771 (savedLayer (eleventhRows5.map IndexedRow.asRow)) (savedLayer (eleventhRows6.map IndexedRow.asRow))) (chooseBatch 32788 (savedLayer (eleventhRows7.map IndexedRow.asRow)) (chooseBatch 36776 (savedLayer (eleventhRows8.map IndexedRow.asRow)) (savedLayer (eleventhRows9.map IndexedRow.asRow))))))

theorem eleventhLayer_sound : ∀ c, RowSound 11 c (eleventhLayer c) :=
  (chooseBatch_sound (chooseBatch_sound (chooseBatch_sound eleventhRows0_sound eleventhRows1_sound) (chooseBatch_sound eleventhRows2_sound (chooseBatch_sound eleventhRows3_sound eleventhRows4_sound))) (chooseBatch_sound (chooseBatch_sound eleventhRows5_sound eleventhRows6_sound) (chooseBatch_sound eleventhRows7_sound (chooseBatch_sound eleventhRows8_sound eleventhRows9_sound))))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
