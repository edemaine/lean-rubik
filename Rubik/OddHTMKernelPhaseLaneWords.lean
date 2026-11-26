module

public import Rubik.OddHTMKernelCosetLaneCoverage
public import Rubik.OddHTMKernelCosetSolutionWords

/-! Saved subgroup solution words certify individual positions in the raw lanes. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate PairedPhaseTwo

def solutionWordLanes (words : List CosetSolutionWord) (corner : Fin 40320) : RawLanes :=
  Vector.ofFn (cosetRepairLane (words.map CosetSolutionWord.position) corner)

def checkSubgroupWord (radius : Nat) (word : CosetSolutionWord) : Bool :=
  decide (word.length ≤ radius) && checkPhaseSolution word.length word.code word.position

theorem solutionWordLanes_sound {radius : Nat} {words : List CosetSolutionWord}
    (checked : words.all (checkSubgroupWord radius) = true) (corner : Fin 40320) :
    RawLaneSound radius corner (solutionWordLanes words corner) := by
  intro g hc marked
  simp only [solutionWordLanes, Vector.getElem_ofFn, Fin.eta] at marked
  obtain ⟨word, used, position⟩ := List.mem_map.mp (cosetRepairLane_mem hc marked)
  obtain ⟨fit, valid⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked word used)
  have solution := solvedBy_mono (checkPhaseSolution_sound valid position.symm) (of_decide_eq_true fit)
  exact ⟨g.property.2, by simpa only [one_mul, inv_inv, Subgroup.coe_inv] using solvedBy_inverse solution⟩

structure SubgroupLaneWordRow where
  corner : Fin 40320
  words : List CosetSolutionWord
  lanes : RawLanes

def SubgroupLaneWordRow.check (radius : Nat) (row : SubgroupLaneWordRow) : Bool :=
  row.words.all (checkSubgroupWord radius) && decide (row.lanes = solutionWordLanes row.words row.corner)

theorem SubgroupLaneWordRow.sound {radius : Nat} {row : SubgroupLaneWordRow}
    (checked : row.check radius = true) : RawLaneSound radius row.corner row.lanes := by
  obtain ⟨words, saved⟩ := Bool.and_eq_true_iff.mp checked
  rw [of_decide_eq_true saved]
  exact solutionWordLanes_sound words row.corner

def savedLaneWordRows (rows : List SubgroupLaneWordRow) (corner : Fin 40320) : RawLanes :=
  ((rows.find? fun row => row.corner == corner).map SubgroupLaneWordRow.lanes).getD (Vector.replicate 24 0)

theorem savedLaneWordRows_sound {radius : Nat} {rows : List SubgroupLaneWordRow}
    (checked : rows.all (SubgroupLaneWordRow.check radius) = true) (corner : Fin 40320) :
    RawLaneSound radius corner (savedLaneWordRows rows corner) := by
  unfold savedLaneWordRows
  cases found : rows.find? (fun row => row.corner == corner) with
  | none => exact RawLaneSound.zero radius corner
  | some row =>
    have used := List.mem_of_find?_eq_some found
    have same := beq_iff_eq.mp (List.find?_some
      (p := fun row : SubgroupLaneWordRow => row.corner == corner) found)
    exact same ▸ SubgroupLaneWordRow.sound (List.all_eq_true.mp checked row used)

def chooseLaneWordRows (cut : Nat) (low high : Fin 40320 → RawLanes) (corner : Fin 40320) : RawLanes :=
  if corner.val < cut then low corner else high corner

theorem chooseLaneWordRows_sound {radius cut : Nat} {low high : Fin 40320 → RawLanes}
    (left : ∀ c, RawLaneSound radius c (low c)) (right : ∀ c, RawLaneSound radius c (high c))
    (corner : Fin 40320) : RawLaneSound radius corner (chooseLaneWordRows cut low high corner) := by
  unfold chooseLaneWordRows
  split
  · exact left corner
  · exact right corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
