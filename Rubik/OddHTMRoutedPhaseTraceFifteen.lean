module

public import Rubik.OddHTMRoutedPhaseTraceFourteen
public import Rubik.OddHTMRoutedPhaseLanes

/-! Saved trace for the radius-15 layer of the corner-zero certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def fifteenthRows0 : List IndexedRow := [
  ⟨0, (2 ^ (20160 * 24) - 1), [(0, 20), (1, 15840), (2, 553)]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifteenthRows0_checked : fifteenthRows0.all (fun r => r.check fourteenthLayer) = true := by
  decide +kernel

theorem fifteenthRows0_sound : ∀ c, RowSound 15 c (savedLayer (fifteenthRows0.map IndexedRow.asRow) c) :=
  checkedIndexedBatch_sound fourteenthLayer_sound fifteenthRows0_checked

def fifteenthLayer : Fin 40320 → Nat :=
  (savedLayer (fifteenthRows0.map IndexedRow.asRow))

theorem fifteenthLayer_sound : ∀ c, RowSound 15 c (fifteenthLayer c) :=
  fifteenthRows0_sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
