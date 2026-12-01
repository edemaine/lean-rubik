module

public import Rubik.Slotnet61Plan
public import Rubik.Slotnet61Layout
import Mathlib.Tactic

/-! Read the selected route at the corresponding entry of the physical table. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Slotnet59 Network

noncomputable def routeBit (q : BalancedColoring) (t : OneTurnStage) : Bool :=
  ((Classical.choose (exists_plan q))[(stageNumber t).val]?).getD false

theorem physical_route_eval (bits : List Bool) (hb : bits.length = 61) :
    eval id (physicalStages.map fun t => colorOption (C := Color) t
      (bits[(stageNumber t).val]?.getD false)) = evalOptions stages bits := by
  have hword : (physicalStages.map fun t => colorOption (C := Color) t
      (bits[(stageNumber t).val]?.getD false)) =
      (physicalStages.map (fun t b => colorOption (C := Fin 6) t b)).zipWith (fun t b => t b) bits := by
    apply List.ext_getElem
    · simp [physicalStages_length, hb]
    · intro i hleft hright
      have hi : i < 61 := by simpa only [List.length_map, physicalStages_length] using hleft
      have hindex : stageNumber (physicalStages[i]'(by simpa [physicalStages_length] using hi)) =
          (⟨i, hi⟩ : Fin 61) := stageNumber_stageAt ⟨i, hi⟩
      simp only [List.getElem_map, List.getElem_zipWith, hindex, Fin.val_mk]
      simp only [List.getElem?_eq_getElem (by rwa [hb]), Option.getD_some]
  rw [hword, physicalStages_color]
  rfl

set_option maxRecDepth 4096 in
theorem routeBit_sorts (q : BalancedColoring) :
    eval id (physicalStages.map fun t => colorOption t (routeBit q t)) q.val = orbitTarget := by
  let bits := Classical.choose (exists_plan q)
  have h := Classical.choose_spec (exists_plan q)
  unfold routeBit
  exact (congrArg (fun p : Equiv.Perm (Fin 24 → Color) => p q.val)
    (physical_route_eval bits h.1)).trans h.2.1

theorem routeBit_rare (q : BalancedColoring) (i : Fin 61) (hi : i ∈ sparseStageList) :
    routeBit q (stageAt i) = rareBit i q := by
  have h := (Classical.choose_spec (exists_plan q)).2.2 i hi
  simpa only [routeBit, stageNumber_stageAt, Option.getD_some] using
    congrArg (fun b : Option Bool => b.getD false) h

end Rubik.Cube.Slotnet61
