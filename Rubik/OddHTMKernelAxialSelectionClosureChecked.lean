module

public import Rubik.OddHTMKernelAxialSelectionClosureRoutes0
public import Rubik.OddHTMKernelAxialSelectionClosureRows0
public import Rubik.OddHTMKernelAxialSelectionClosureRoutes1
public import Rubik.OddHTMKernelAxialSelectionClosureRows1
public import Rubik.OddHTMKernelAxialSelectionClosureRoutes2
public import Rubik.OddHTMKernelAxialSelectionClosureRows2
public import Rubik.OddHTMKernelAxialSelectionClosureRoutes3
public import Rubik.OddHTMKernelAxialSelectionClosureRows3
public import Rubik.OddHTMKernelAxialSelectionClosureRoutes4
public import Rubik.OddHTMKernelAxialSelectionClosureRows4
public import Rubik.OddHTMKernelAxialSelectionClosureRoutes5
public import Rubik.OddHTMKernelAxialSelectionClosureRows5
public import Rubik.OddHTMKernelAxialSelectionClosureRoutes6
public import Rubik.OddHTMKernelAxialSelectionClosureRows6
public import Rubik.OddHTMKernelAxialSelectionClosureRoutes7
public import Rubik.OddHTMKernelAxialSelectionClosureRows7
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem orbitRouteGroups_checked (g : Fin 3) (group : Fin 8) :
    checkOrbitRouteGroup g group = true := by
  fin_cases group
  · exact orbitRouteGroup0_checked g
  · exact orbitRouteGroup1_checked g
  · exact orbitRouteGroup2_checked g
  · exact orbitRouteGroup3_checked g
  · exact orbitRouteGroup4_checked g
  · exact orbitRouteGroup5_checked g
  · exact orbitRouteGroup6_checked g
  · exact orbitRouteGroup7_checked g

private theorem orbitRoutes_checked (g : Fin 3) (block : Fin 64) :
    checkOrbitRouteSlice orbitClosureRoute g block = true := by
  let group : Fin 8 := ⟨block.val / 8, by have := block.isLt; omega⟩
  let offset : Fin 8 := ⟨block.val % 8, Nat.mod_lt _ (by decide)⟩
  have index : 8 * group.val + offset.val = block.val := Nat.div_add_mod _ _
  have hit := List.all_eq_true.mp (orbitRouteGroups_checked g group) offset (List.mem_finRange offset)
  change checkOrbitRouteSlice orbitClosureRoute g ⟨_, _⟩ = true at hit
  have same : (⟨8 * group.val + offset.val, by have := group.isLt; have := offset.isLt; omega⟩ : Fin 64) =
      block := Fin.ext index
  exact same ▸ hit

private theorem orbitRowsGroups_checked (group : Fin 32) : checkOrbitRowsGroup group = true := by
  fin_cases group
  · exact orbitRowsGroup0_checked
  · exact orbitRowsGroup1_checked
  · exact orbitRowsGroup2_checked
  · exact orbitRowsGroup3_checked
  · exact orbitRowsGroup4_checked
  · exact orbitRowsGroup5_checked
  · exact orbitRowsGroup6_checked
  · exact orbitRowsGroup7_checked
  · exact orbitRowsGroup8_checked
  · exact orbitRowsGroup9_checked
  · exact orbitRowsGroup10_checked
  · exact orbitRowsGroup11_checked
  · exact orbitRowsGroup12_checked
  · exact orbitRowsGroup13_checked
  · exact orbitRowsGroup14_checked
  · exact orbitRowsGroup15_checked
  · exact orbitRowsGroup16_checked
  · exact orbitRowsGroup17_checked
  · exact orbitRowsGroup18_checked
  · exact orbitRowsGroup19_checked
  · exact orbitRowsGroup20_checked
  · exact orbitRowsGroup21_checked
  · exact orbitRowsGroup22_checked
  · exact orbitRowsGroup23_checked
  · exact orbitRowsGroup24_checked
  · exact orbitRowsGroup25_checked
  · exact orbitRowsGroup26_checked
  · exact orbitRowsGroup27_checked
  · exact orbitRowsGroup28_checked
  · exact orbitRowsGroup29_checked
  · exact orbitRowsGroup30_checked
  · exact orbitRowsGroup31_checked

private theorem orbitRows_checked (middle : EdgeMask) (valid : middle ∈ middleMasks) :
    checkOrbitClosureRow orbitClosureRow orbitClosureRoute middle = true := by
  rw [← coverMiddleMasks_eq] at valid
  obtain ⟨i, fits, same⟩ := List.getElem_of_mem valid
  have iValid : i < 495 := by simpa using fits
  let group : Fin 32 := ⟨i / 16, by omega⟩
  let offset : Fin 16 := ⟨i % 16, Nat.mod_lt _ (by decide)⟩
  have index : 16 * group.val + offset.val = i := Nat.div_add_mod _ _
  have check := List.all_eq_true.mp (orbitRowsGroups_checked group) offset (List.mem_finRange offset)
  change (if h : 16 * group.val + offset.val < 495 then checkSavedOrbitRow ⟨_, h⟩
    else true) = true at check
  have checkAtI : checkSavedOrbitRow ⟨i, iValid⟩ = true := by
    simpa only [index, dite_eq_left iValid] using check
  have rowAtI : coverMiddleMasks[i] = middle := by simpa using same
  simpa only [checkSavedOrbitRow, rowAtI] using checkAtI

theorem selected_axial_false_of_savedOrbitClosure (w : List (Fin 18))
    (empty : orbitClosureSelected orbitClosureRow (recordedWordKey w).1 = false) (axis : Fin 16) :
    selected (recordedAxialKey axis (recordedWordKey w)).1 = false :=
  selected_axial_false_of_orbitClosure orbitClosureRoute_bounded orbitRoutes_checked orbitRows_checked w empty axis

end Rubik.Cube.Odd.HTM.KernelCover
