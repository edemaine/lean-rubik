module

public import Rubik.OddHTMRoutedPhaseTraceTenPartA
public import Rubik.OddHTMRoutedPhaseTraceTenPartB
public import Rubik.OddHTMRoutedPhaseTraceTenPartC
public import Rubik.OddHTMRoutedPhaseTraceTenPartD
public import Rubik.OddHTMRoutedPhaseTraceTenPartE
public import Rubik.OddHTMRoutedPhaseTraceTenPartF
public import Rubik.OddHTMRoutedPhaseTraceTenPartG
public import Rubik.OddHTMRoutedPhaseTraceTenPartH

/-! Saved trace for the radius-10 layer of the corner-zero certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def tenthLayer : Fin 40320 → Nat :=
  (chooseBatch 20500 (chooseBatch 9968 (chooseBatch 4837 (chooseBatch 1303 (savedLayer (tenthRows0.map IndexedRow.asRow)) (chooseBatch 3077 (savedLayer (tenthRows1.map IndexedRow.asRow)) (savedLayer (tenthRows2.map IndexedRow.asRow)))) (chooseBatch 6611 (savedLayer (tenthRows3.map IndexedRow.asRow)) (chooseBatch 8325 (savedLayer (tenthRows4.map IndexedRow.asRow)) (savedLayer (tenthRows5.map IndexedRow.asRow))))) (chooseBatch 15511 (chooseBatch 12124 (savedLayer (tenthRows6.map IndexedRow.asRow)) (chooseBatch 13729 (savedLayer (tenthRows7.map IndexedRow.asRow)) (savedLayer (tenthRows8.map IndexedRow.asRow)))) (chooseBatch 16862 (savedLayer (tenthRows9.map IndexedRow.asRow)) (chooseBatch 18574 (savedLayer (tenthRows10.map IndexedRow.asRow)) (savedLayer (tenthRows11.map IndexedRow.asRow)))))) (chooseBatch 31105 (chooseBatch 25820 (chooseBatch 22371 (savedLayer (tenthRows12.map IndexedRow.asRow)) (chooseBatch 23771 (savedLayer (tenthRows13.map IndexedRow.asRow)) (savedLayer (tenthRows14.map IndexedRow.asRow)))) (chooseBatch 27562 (savedLayer (tenthRows15.map IndexedRow.asRow)) (chooseBatch 29378 (savedLayer (tenthRows16.map IndexedRow.asRow)) (savedLayer (tenthRows17.map IndexedRow.asRow))))) (chooseBatch 36662 (chooseBatch 33068 (savedLayer (tenthRows18.map IndexedRow.asRow)) (chooseBatch 34793 (savedLayer (tenthRows19.map IndexedRow.asRow)) (savedLayer (tenthRows20.map IndexedRow.asRow)))) (chooseBatch 38100 (savedLayer (tenthRows21.map IndexedRow.asRow)) (chooseBatch 40024 (savedLayer (tenthRows22.map IndexedRow.asRow)) (savedLayer (tenthRows23.map IndexedRow.asRow)))))))

theorem tenthLayer_sound : ∀ c, RowSound 10 c (tenthLayer c) :=
  (chooseBatch_sound (chooseBatch_sound (chooseBatch_sound (chooseBatch_sound tenthRows0_sound (chooseBatch_sound tenthRows1_sound tenthRows2_sound)) (chooseBatch_sound tenthRows3_sound (chooseBatch_sound tenthRows4_sound tenthRows5_sound))) (chooseBatch_sound (chooseBatch_sound tenthRows6_sound (chooseBatch_sound tenthRows7_sound tenthRows8_sound)) (chooseBatch_sound tenthRows9_sound (chooseBatch_sound tenthRows10_sound tenthRows11_sound)))) (chooseBatch_sound (chooseBatch_sound (chooseBatch_sound tenthRows12_sound (chooseBatch_sound tenthRows13_sound tenthRows14_sound)) (chooseBatch_sound tenthRows15_sound (chooseBatch_sound tenthRows16_sound tenthRows17_sound))) (chooseBatch_sound (chooseBatch_sound tenthRows18_sound (chooseBatch_sound tenthRows19_sound tenthRows20_sound)) (chooseBatch_sound tenthRows21_sound (chooseBatch_sound tenthRows22_sound tenthRows23_sound)))))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
