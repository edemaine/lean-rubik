module

public import Rubik.OddHTMKernelCosetColumns
import Mathlib.Tactic

/-! Check shared edge columns first and use the lane sources only on the remaining positions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def checkCosetColumnsWithLanes (points : Nat) (columns : List (RowPull × Nat))
    (lanes : List (RowPull × SavedLanes)) : Bool :=
  let covered := columnUnion columns
  if covered == cosetFullLane then true
  else checkCosetLanesFor (physicalBits ^^^ packColumnBits covered) points lanes

theorem CosetRowSound.of_checked_columns_with_lanes {base : PositionPerm} {budget points : Nat}
    {corner : Fin 40320} {columns : List (RowPull × Nat)} {lanes : List (RowPull × SavedLanes)}
    (initial : CosetRowSound base budget corner points)
    (columnSources : ∀ source ∈ columns,
      TranslatedRowSound base budget corner (source.1, packColumnBits source.2))
    (laneSources : ∀ source ∈ lanes,
      TranslatedRowSound base budget corner (source.1, packSavedLanes source.2))
    (checked : checkCosetColumnsWithLanes points columns lanes = true) :
    CosetRowSound base budget corner physicalBits := by
  have shared := CosetRowSound.of_translated_columns columnSources
  unfold checkCosetColumnsWithLanes at checked
  dsimp only at checked
  split at checked
  · rename_i full
    have packed : packColumnBits cosetFullLane = physicalBits := by decide +kernel
    rwa [beq_iff_eq.mp full, packed] at shared
  · exact shared.columns_and_remainder (.of_checked_lanes_for initial laneSources checked)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
