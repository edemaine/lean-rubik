module

public import Rubik.OddHTMKernelCosetSolutionWords
public import Rubik.OddHTMKernelRawCosetColumnCover

/-! Twelve saved solution words can complete an entire outer-edge column of a coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

structure CosetSolutionColumn where
  corner : Fin 40320
  edge : Fin 40320
  witnesses : Vector (Nat × Nat) 12

def CosetSolutionColumn.word (column : CosetSolutionColumn) (m : Fin 12) : CosetSolutionWord :=
  let (length, code) := column.witnesses[m.val]
  ⟨(column.corner, column.edge, m), length, code⟩

def CosetSolutionColumn.check (undoBase : List (Fin 18)) (budget : Nat) (column : CosetSolutionColumn) : Bool :=
  (List.finRange 12).all fun m => (column.word m).check undoBase budget

def cosetSolutionEdges (columns : List CosetSolutionColumn) (corner : Fin 40320) : List (Fin 40320) :=
  (columns.filter fun column => column.corner == corner).map CosetSolutionColumn.edge

theorem cosetSolutionEdges_sound {base : PositionPerm} {undoBase : List (Fin 18)} {budget : Nat}
    {columns : List CosetSolutionColumn} (inverse : eval action (undoBase.map turnAt) = base⁻¹)
    (checked : columns.all (CosetSolutionColumn.check undoBase budget) = true) (corner : Fin 40320) :
    CosetRowSound base budget corner (rawColumnHoleBits corner (cosetSolutionEdges columns corner)) := by
  let words := columns.flatMap fun column => (List.finRange 12).map column.word
  have allWords : words.all (CosetSolutionWord.check undoBase budget) = true := by
    apply List.all_eq_true.mpr
    intro word member
    obtain ⟨column, used, membership⟩ := List.mem_flatMap.mp member
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp membership
    exact List.all_eq_true.mp (List.all_eq_true.mp checked column used) m hm
  apply rawColumnHoleBits_sound_of_positions (positions := words.map CosetSolutionWord.position)
  · simpa only [CosetSolutionWord.rows, List.map_map, Function.comp_def] using
      CosetSolutionWord.rows_sound inverse allWords corner
  · intro e edge m
    obtain ⟨column, hasCorner, rfl⟩ := List.mem_map.mp edge
    obtain ⟨used, same⟩ := List.mem_filter.mp hasCorner
    exact List.mem_map.mpr ⟨column.word m,
      List.mem_flatMap.mpr ⟨column, used, List.mem_map_of_mem (List.mem_finRange m)⟩,
      Prod.ext (beq_iff_eq.mp same) rfl⟩

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
