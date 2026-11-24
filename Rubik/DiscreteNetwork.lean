module

public import Rubik.DiscreteNetworkData
public meta import Rubik.DiscreteNetworkData
import Mathlib.Tactic

/-! The supplementary binary splitters form a universal color solver. -/

@[expose] public section

namespace Rubik.Cube.DiscreteNetwork

open Network

private theorem colorNetwork_append {n : ℕ} (a b : List (List (Fin n × Fin n))) :
    colorNetwork (C := Color) (a ++ b) = colorNetwork a ++ colorNetwork b := List.map_append

set_option maxRecDepth 3000 in
private theorem sort_rest (q : Fin 16 → Color)
    (hq : Reorders (Fin.addCases (motive := fun _ => Color) (pairTarget 1 3) (pairTarget 2 4)) q) :
    CanSolve (colorNetwork (restSwaps ++ middleSwaps.map (liftSwaps (Fin.castAdd 8)) ++
      rightSwaps.map (liftSwaps (Fin.natAdd 8)))) (Fin.addCases (motive := fun _ => Color) (pairTarget 1 3) (pairTarget 2 4)) q := by
  let flag := fun c : Color => decide (c = 1 ∨ c = 3)
  have hl : ∀ i, flag (pairTarget 1 3 i) = true := by intro i; fin_cases i <;> rfl
  have hr : ∀ i, flag (pairTarget 2 4 i) = false := by intro i; fin_cases i <;> rfl
  have hc : pack (flag ∘ Fin.addCases (motive := fun _ => Color) (pairTarget 1 3) (pairTarget 2 4)) = (255 : BitVec 16) := by
    rw [pack_partition _ _ flag hl hr]
    decide
  have hbinary : ∀ x : BitVec 16,
      x.cpop.toNat = (pack (flag ∘ Fin.addCases (motive := fun _ => Color) (pairTarget 1 3) (pairTarget 2 4))).cpop.toNat →
      CanSolve (bitNetwork restSwaps) (pack (flag ∘ Fin.addCases (motive := fun _ => Color) (pairTarget 1 3) (pairTarget 2 4))) x := by
    rw [hc]
    exact split_rest
  have h := sort_of_split _ _ flag hl hr restSwaps (colorNetwork middleSwaps) (colorNetwork rightSwaps) hbinary
    (pairNetwork_correct _ (checkBinary_correct _ _ _ split_pairs.2.1) 1 3 (by decide))
    (pairNetwork_correct _ (checkBinary_correct _ _ _ split_pairs.2.2) 2 4 (by decide)) q hq
  simp only [colorNetwork_append, colorNetwork_onLeft, colorNetwork_onRight]
  exact h

set_option maxRecDepth 3000 in
private theorem sort_ordered (q : Fin 24 → Color) (hq : Reorders target q) :
    CanSolve (colorNetwork logicalSwaps) target q := by
  let tail : Fin 16 → Color := Fin.addCases (motive := fun _ => Color) (pairTarget 1 3) (pairTarget 2 4)
  let flag := fun c : Color => decide (c = 0 ∨ c = 5)
  have hl : ∀ i, flag (pairTarget 0 5 i) = true := by intro i; fin_cases i <;> rfl
  have hr : ∀ i, flag (tail i) = false := by intro i; fin_cases i <;> rfl
  have hc : pack (flag ∘ target) = (255 : BitVec 24) := by
    change pack (flag ∘ Fin.addCases (motive := fun _ => Color) (pairTarget 0 5) tail) = _
    rw [pack_partition _ _ flag hl hr]
    decide
  have hbinary : ∀ x : BitVec 24, x.cpop.toNat = (pack (flag ∘ target)).cpop.toNat →
      CanSolve (bitNetwork firstSwaps) (pack (flag ∘ target)) x := by
    rw [hc]
    exact split_first
  have h := sort_of_split (pairTarget 0 5) tail flag hl hr firstSwaps (colorNetwork leftSwaps) _
    hbinary (pairNetwork_correct _ (checkBinary_correct _ _ _ split_pairs.1) 0 5 (by decide))
      (fun q hq => by
        simpa only [colorNetwork_append, colorNetwork_onLeft, colorNetwork_onRight] using sort_rest q hq) q hq
  simp only [logicalSwaps, tailSwaps, colorNetwork_append, colorNetwork_onLeft, colorNetwork_onRight]
  exact h

set_option maxRecDepth 3000 in
theorem sorts (q : Fin 24 → Color) (hq : Reorders orbitTarget q) :
    CanSolve (colorNetwork (templates.map StageTemplate.swaps)) orbitTarget q := by
  have hq' : Reorders target (q ∘ wireOrder) := by
    obtain ⟨p, rfl⟩ := hq
    refine ⟨wireOrder.trans (p.trans wireOrder.symm), ?_⟩
    rw [← ordered_target]
    funext i
    exact congrArg orbitTarget (wireOrder.apply_symm_apply (p (wireOrder i))).symm
  have h := (sort_ordered _ hq').relabelWires wireOrder
  have hc (f : Fin 24 → Color) : (f ∘ wireOrder) ∘ wireOrder.symm = f :=
    funext fun i => congrArg f (wireOrder.apply_symm_apply i)
  rwa [← ordered_target, hc, hc, ← templates_swaps] at h

end Rubik.Cube.DiscreteNetwork
