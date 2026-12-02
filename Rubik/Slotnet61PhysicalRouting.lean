module

public import Rubik.Slotnet61Physical
public import Rubik.Slotnet61Routing
public import Rubik.Slotnet59Pairs
import Mathlib.Tactic

/-! Relate the physical table to the smaller wire splitters checked in the
routing proof. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Network TwoOptionNetwork

def liftOptions {n m : ℕ} (whereTo : Fin n → Fin m) (options : SwapOptions n) : SwapOptions m :=
  fun b => (options b).map fun s => (whereTo s.1, whereTo s.2)

private theorem swap_castAdd {n m : ℕ} (a b j : Fin n) :
    Equiv.swap (a.castAdd m) (b.castAdd m) (j.castAdd m) = (Equiv.swap a b j).castAdd m := by
  simp only [Equiv.swap_apply_def, Fin.castAdd_inj]
  split <;> first | rfl | (split <;> rfl)

private theorem swap_natAdd {n m : ℕ} (a b j : Fin m) :
    Equiv.swap (a.natAdd n) (b.natAdd n) (j.natAdd n) = (Equiv.swap a b j).natAdd n := by
  simp only [Equiv.swap_apply_def, Fin.natAdd_inj]
  split <;> first | rfl | (split <;> rfl)

private theorem castAdd_ne_natAdd {n m : ℕ} (i : Fin n) (j : Fin m) :
    i.castAdd m ≠ j.natAdd n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  have := i.isLt
  omega

private theorem lift_left_swap {n m : ℕ} {C : Type*} (s : Fin n × Fin n) :
    onLeft (m := m) (colorSwap (C := C) s) =
      colorSwap (s.1.castAdd m, s.2.castAdd m) := by
  apply Equiv.ext
  intro q
  funext i
  refine Fin.addCases (motive := fun i => _ = _) ?_ ?_ i
  · intro j
    change Fin.addCases (fun k => q ((Equiv.swap s.1 s.2 k).castAdd m))
        (q ∘ Fin.natAdd n) (j.castAdd m) =
      q (Equiv.swap (s.1.castAdd m) (s.2.castAdd m) (j.castAdd m))
    rw [Fin.addCases_left, swap_castAdd]
  · intro j
    change Fin.addCases (fun k => q ((Equiv.swap s.1 s.2 k).castAdd m))
        (q ∘ Fin.natAdd n) (j.natAdd n) =
      q (Equiv.swap (s.1.castAdd m) (s.2.castAdd m) (j.natAdd n))
    rw [Fin.addCases_right, Equiv.swap_apply_of_ne_of_ne
      (castAdd_ne_natAdd s.1 j).symm (castAdd_ne_natAdd s.2 j).symm]
    rfl

private theorem lift_right_swap {n m : ℕ} {C : Type*} (s : Fin m × Fin m) :
    onRight (n := n) (colorSwap (C := C) s) =
      colorSwap (s.1.natAdd n, s.2.natAdd n) := by
  apply Equiv.ext
  intro q
  funext i
  refine Fin.addCases (motive := fun i => _ = _) ?_ ?_ i
  · intro j
    change Fin.addCases (q ∘ Fin.castAdd m) (fun k => q ((Equiv.swap s.1 s.2 k).natAdd n))
        (j.castAdd m) = q (Equiv.swap (s.1.natAdd n) (s.2.natAdd n) (j.castAdd m))
    rw [Fin.addCases_left, Equiv.swap_apply_of_ne_of_ne
      (castAdd_ne_natAdd j s.1) (castAdd_ne_natAdd j s.2)]
    rfl
  · intro j
    change Fin.addCases (q ∘ Fin.castAdd m) (fun k => q ((Equiv.swap s.1 s.2 k).natAdd n))
        (j.natAdd n) = q (Equiv.swap (s.1.natAdd n) (s.2.natAdd n) (j.natAdd n))
    rw [Fin.addCases_right, swap_natAdd]

private theorem lift_left_word {n m : ℕ} {C : Type*} (swaps : List (Fin n × Fin n)) :
    onLeft (m := m) (eval (colorSwap (C := C)) swaps) =
      eval colorSwap (swaps.map fun s => (s.1.castAdd m, s.2.castAdd m)) := by
  induction swaps with
  | nil =>
    apply Equiv.ext
    intro q
    exact (groups n m C).symm_apply_apply q
  | cons s swaps ih =>
    simp only [List.map_cons, eval_cons, ← ih, ← lift_left_swap (m := m) (C := C) s]
    apply Equiv.ext
    intro q
    simp [onLeft, Equiv.Perm.mul_apply]; rfl

theorem lift_right_word {n m : ℕ} {C : Type*} (swaps : List (Fin m × Fin m)) :
    onRight (n := n) (eval (colorSwap (C := C)) swaps) =
      eval colorSwap (swaps.map fun s => (s.1.natAdd n, s.2.natAdd n)) := by
  induction swaps with
  | nil =>
    apply Equiv.ext
    intro q
    exact (groups n m C).symm_apply_apply q
  | cons s swaps ih =>
    simp only [List.map_cons, eval_cons, ← ih, ← lift_right_swap (n := n) (C := C) s]
    apply Equiv.ext
    intro q
    simp [onRight, Equiv.Perm.mul_apply]; rfl

def tailOptions : List (SwapOptions 16) :=
  split16 ++ ((finish 1).map (liftOptions (Fin.castAdd 8))) ++
    ((finish 2).map (liftOptions (Fin.natAdd 8)))

def fullOptions : List (SwapOptions 24) :=
  split24 ++ ((finish 0).map (liftOptions (Fin.castAdd 16))) ++
    (tailOptions.map (liftOptions (Fin.natAdd 8)))

private theorem colorStages_lift_left {n m : ℕ} (options : List (SwapOptions n)) :
    colorStages (options.map (liftOptions (Fin.castAdd m))) =
      (colorStages options).map (fun stage b => onLeft (m := m) (stage b)) := by
  simp only [colorStages, List.map_map, Function.comp_def, liftOptions]
  apply List.map_congr_left
  intro stage _
  funext b
  exact (lift_left_word (stage b)).symm

theorem colorStages_lift_right {n m : ℕ} (options : List (SwapOptions m)) :
    colorStages (options.map (liftOptions (Fin.natAdd n))) =
      (colorStages options).map (fun stage b => onRight (n := n) (stage b)) := by
  simp only [colorStages, List.map_map, Function.comp_def, liftOptions]
  apply List.map_congr_left
  intro stage _
  funext b
  exact (lift_right_word (stage b)).symm

private theorem colorStages_append {n : ℕ} (a b : List (SwapOptions n)) :
    colorStages (a ++ b) = colorStages a ++ colorStages b :=
  List.map_append

private theorem tailOptions_color : colorStages tailOptions = tail := by
  simp only [tailOptions, tail, colorStages_append, colorStages_lift_left, colorStages_lift_right]

theorem fullOptions_color : colorStages fullOptions = stages := by
  simp only [fullOptions, stages, colorStages_append, colorStages_lift_left,
    colorStages_lift_right, tailOptions_color]

private theorem physical_options_checked :
    physicalStages.map (fun t => (Slotnet59.optionSwaps t false, Slotnet59.optionSwaps t true)) =
      fullOptions.map (fun t => (t false, t true)) := by
  decide +kernel

theorem colorStages_of_checked_options (physical : List OneTurnStage) (options : List (SwapOptions 24))
    (hcheck : physical.map (fun t => (Slotnet59.optionSwaps t false, Slotnet59.optionSwaps t true)) =
      options.map (fun t => (t false, t true))) :
    physical.map (fun t b => Slotnet59.colorOption t b) = colorStages options := by
  have h := congrArg (List.map fun p => chooseSwaps p.1 p.2) hcheck
  simp only [List.map_map] at h
  have hphys :
      (fun t : OneTurnStage => chooseSwaps (Slotnet59.optionSwaps t false)
        (Slotnet59.optionSwaps t true)) = Slotnet59.optionSwaps := by
    funext t b
    cases b <;> rfl
  have hfull :
      (fun t : SwapOptions 24 => chooseSwaps (t false) (t true)) = id := by
    funext t b
    cases b <;> rfl
  simp only [Function.comp_def, hphys, hfull, List.map_id] at h
  rw [← h]
  simp [colorStages, Slotnet59.colorOption]

theorem physicalStages_color :
    physicalStages.map (fun t b => Slotnet59.colorOption t b) = stages := by
  rw [← fullOptions_color]
  exact colorStages_of_checked_options _ _ physical_options_checked

theorem physical_sorts (q : Fin 24 → Color) (hq : Reorders orbitTarget q) :
    Routes (physicalStages.map fun t b => Slotnet59.colorOption t b) q orbitTarget := by
  rw [physicalStages_color]
  exact sorts q hq

end Rubik.Cube.Slotnet61
