module

public import Rubik.Physical61Data
public import Rubik.SplitMask
public meta import Rubik.Physical61Data
public meta import Rubik.Network
import Rubik.NetworkBitmap
import Mathlib.Tactic

/-! Universality of the 61 physical templates on the full 24-wire orbit. -/

@[expose] public section

namespace Rubik.Cube

open Network

/-- All wire permutations after the first group of eight has been separated. -/
def physical61TailSwaps : List (List (Fin 16 × Fin 16)) :=
  middleSplit ++ middlePairSplit.map (liftSwaps (Fin.castAdd 8)) ++
    finalPairSplit.map (liftSwaps (Fin.natAdd 8))

def physical61Swaps : List (List (Fin 24 × Fin 24)) :=
  split24to8 ++ split8to4.map (liftSwaps (Fin.castAdd 16)) ++
    physical61TailSwaps.map (liftSwaps (Fin.natAdd 8))

theorem physical61Swaps_eq : physical61Templates.map StageTemplate.swaps = physical61Swaps := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem middleSplit_correct (x : BitVec 16) (hx : x.cpop.toNat = 8) :
    CanSolve (bitNetwork middleSplit) (255 : BitVec 16) x := by
  apply canSolve_of_bitmap_eq ?_ hx
  decide +kernel

private theorem middlePairSplit_correct (x : BitVec 8) (hx : x.cpop.toNat = 4) :
    CanSolve (bitNetwork middlePairSplit) (15 : BitVec 8) x := by
  apply canSolve_of_bitmap_eq ?_ hx
  decide +kernel

private theorem finalPairSplit_correct (x : BitVec 8) (hx : x.cpop.toNat = 4) :
    CanSolve (bitNetwork finalPairSplit) (15 : BitVec 8) x := by
  apply canSolve_of_bitmap_eq ?_ hx
  decide +kernel

private theorem colorNetwork_append {n : ℕ} {C : Type*}
    (a b : List (List (Fin n × Fin n))) :
    colorNetwork (C := C) (a ++ b) = colorNetwork a ++ colorNetwork b := List.map_append

def pairMask (stages : List (List (Fin 8 × Fin 8))) (a b : Color) :
    (Fin 8 → Color) → List Bool :=
  splitMask (n := 4) (m := 4) (pairTarget a b) (fun c => decide (c = a)) stages
    (fun _ => []) (fun _ => [])

private theorem pairMask_correct (stages : List (List (Fin 8 × Fin 8)))
    (hcheck : ∀ x : BitVec 8, x.cpop.toNat = 4 → CanSolve (bitNetwork stages) 15 x)
    (a b : Color) (hab : a ≠ b) (q : Fin 8 → Color) (hq : Reorders (pairTarget a b) q) :
    (pairMask stages a b q).length = (colorNetwork (C := Color) stages).length ∧
      runMask (colorNetwork stages) (pairMask stages a b q) q = pairTarget a b := by
  let flag := fun c : Color => decide (c = a)
  have hl : ∀ _ : Fin 4, flag a = true := fun _ => by simp [flag]
  have hr : ∀ _ : Fin 4, flag b = false := fun _ => by simp [flag, hab.symm]
  have htarget : pack (flag ∘ pairTarget a b) =
      (15 : BitVec 8) := (pack_partition _ _ flag hl hr).trans (by decide)
  have hc : ∀ x : BitVec 8,
      x.cpop.toNat = (pack (flag ∘ pairTarget a b)).cpop.toNat →
      CanSolve (bitNetwork stages)
        (pack (flag ∘ pairTarget a b)) x := by
    rwa [htarget]
  have h := splitMask_spec (fun _ : Fin 4 => a) (fun _ : Fin 4 => b) flag hl hr stages
    [] [] (fun _ => []) (fun _ => []) hc
    (fun q' ⟨_, he⟩ => ⟨rfl, he⟩) (fun q' ⟨_, he⟩ => ⟨rfl, he⟩) q hq
  simpa only [pairMask, pairTarget, List.map_nil, List.append_nil] using h

def physical61TailMask : (Fin 16 → Color) → List Bool :=
  splitMask (n := 8) (m := 8) tailTarget (fun c => decide (c = 2 ∨ c = 3)) middleSplit
    (pairMask middlePairSplit 2 3) (pairMask finalPairSplit 4 5)

private theorem physical61TailMask_correct (q : Fin 16 → Color) (hq : Reorders tailTarget q) :
    (physical61TailMask q).length = (colorNetwork (C := Color) physical61TailSwaps).length ∧
      runMask (colorNetwork physical61TailSwaps) (physical61TailMask q) q = tailTarget := by
  let flag := fun c : Color => decide (c = 2 ∨ c = 3)
  have hl : ∀ i : Fin 8, flag (pairTarget 2 3 i) = true := by
    intro i
    fin_cases i <;> decide
  have hr : ∀ i : Fin 8, flag (pairTarget 4 5 i) = false := by
    intro i
    fin_cases i <;> decide
  have hc : ∀ x : BitVec 16,
      x.cpop.toNat = (pack (flag ∘ tailTarget)).cpop.toNat →
      CanSolve (bitNetwork middleSplit) (pack (flag ∘ tailTarget)) x := by
    have hmask : pack (flag ∘ tailTarget) = (255 : BitVec 16) :=
      (pack_partition _ _ flag hl hr).trans (by decide)
    rw [hmask]
    exact middleSplit_correct
  rw [physical61TailSwaps, colorNetwork_append, colorNetwork_append, colorNetwork_onLeft, colorNetwork_onRight]
  exact splitMask_spec _ _ flag hl hr middleSplit _ _ _ _ hc
    (pairMask_correct _ middlePairSplit_correct 2 3 (by decide))
    (pairMask_correct _ finalPairSplit_correct 4 5 (by decide)) q hq

/-- Route one physical orbit through binary projections of sizes 24, 16,
and 8, retaining the choices in physical stage order. -/
def physical61Mask : (Fin 24 → Color) → List Bool :=
  splitMask (n := 8) (m := 16) orbitTarget (fun c => decide (c = 0 ∨ c = 1)) split24to8
    (pairMask split8to4 0 1) physical61TailMask

theorem physical61Mask_correct (q : Fin 24 → Color) (hq : Reorders orbitTarget q) :
    (physical61Mask q).length = (colorNetwork (C := Color) physical61Swaps).length ∧
      runMask (colorNetwork physical61Swaps) (physical61Mask q) q = orbitTarget := by
  let flag := fun c : Color => decide (c = 0 ∨ c = 1)
  have hl : ∀ i : Fin 8, flag (pairTarget 0 1 i) = true := by
    intro i
    fin_cases i <;> decide
  have hr : ∀ i : Fin 16, flag (tailTarget i) = false := by
    intro i
    fin_cases i <;> decide
  have hc : ∀ x : BitVec 24,
      x.cpop.toNat = (pack (flag ∘ orbitTarget)).cpop.toNat →
      CanSolve (bitNetwork split24to8) (pack (flag ∘ orbitTarget)) x := by
    have hmask : pack (flag ∘ orbitTarget) = (255 : BitVec 24) :=
      (pack_partition _ _ flag hl hr).trans (by decide)
    rw [hmask]
    exact split24to8_correct
  rw [physical61Swaps, colorNetwork_append, colorNetwork_append, colorNetwork_onLeft, colorNetwork_onRight]
  exact splitMask_spec _ _ flag hl hr split24to8 _ _ _ _ hc
    (pairMask_correct _ split8to4_correct 0 1 (by decide)) physical61TailMask_correct q hq

/-- The actual reorientations of the appendix words still give a universal
61-stage schedule on the 24 center stickers. -/
theorem physical61_sorts (q : Fin 24 → Color) (hq : Reorders orbitTarget q) :
    CanSolve (colorNetwork physical61Swaps) orbitTarget q := by
  have h := runMask_sublist (colorNetwork physical61Swaps) (physical61Mask q) q
  rwa [(physical61Mask_correct q hq).2] at h

end Rubik.Cube
