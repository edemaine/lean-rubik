module

public import Rubik.Slotnet61Plan
public import Rubik.Slotnet61ChoiceDistribution
public import Rubik.Slotnet61Layout
import Mathlib.Tactic

/-! Read the selected route at the corresponding entry of the physical table. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Slotnet59 Network

noncomputable def routeBit (q : BalancedColoring) (t : OneTurnStage) : Bool :=
  ((Classical.choose (exists_plan q))[(stageNumber t).val]?).getD false

theorem routeBit_sorts (q : BalancedColoring) :
    eval id (physicalStages.map fun t => colorOption t (routeBit q t)) q.val = orbitTarget := by
  let bits := Classical.choose (exists_plan q)
  have h := Classical.choose_spec (exists_plan q)
  have hb : bits.length = 61 := h.1
  have hword : (physicalStages.map fun t => colorOption t (routeBit q t)) =
      (physicalStages.map (fun t b => colorOption (C := Fin 6) t b)).zipWith (fun t b => t b) bits := by
    apply List.ext_getElem
    · simp [physicalStages_length, hb]
    · intro i hleft hright
      have hi : i < 61 := by simpa only [List.length_map, physicalStages_length] using hleft
      have hindex : stageNumber (physicalStages[i]'(by simpa [physicalStages_length] using hi)) =
          (⟨i, hi⟩ : Fin 61) := stageNumber_stageAt ⟨i, hi⟩
      simp only [List.getElem_map, List.getElem_zipWith, routeBit, hindex, Fin.val_mk]
      rw [show (Classical.choose (exists_plan q))[i]? = some (bits[i]'(by rwa [hb])) from
        List.getElem?_eq_getElem (by rwa [hb])]
      rfl
  rw [hword, physicalStages_color]
  exact h.2.1

theorem routeBit_rare (q : BalancedColoring) (i : Fin 61) (hi : i = 0 ∨ i = 1 ∨ i = 31) :
    routeBit q (stageAt i) = rareBit i q := by
  have h := (Classical.choose_spec (exists_plan q)).2.2
  rcases hi with rfl | rfl | rfl
  · simpa [routeBit, stageNumber_stageAt, rareBit] using
      congrArg (fun b : Option Bool => b.getD false) h.1
  · simpa [routeBit, stageNumber_stageAt, rareBit] using
      congrArg (fun b : Option Bool => b.getD false) h.2.1
  · simpa [routeBit, stageNumber_stageAt, rareBit] using
      congrArg (fun b : Option Bool => b.getD false) h.2.2

end Rubik.Cube.Slotnet61
