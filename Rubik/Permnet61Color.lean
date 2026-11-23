module

public import Rubik.NetworkCompose
public import Rubik.Permnet61
import Mathlib.Tactic

/-! The five phases of permnet61 solve a full 24-wire color orbit. -/

@[expose] public section

namespace Rubik.Network

abbrev Color := Fin 6

def pairTarget (a b : Color) : Fin 8 → Color :=
  Fin.addCases (motive := fun _ => Color) (fun _ : Fin 4 => a) (fun _ : Fin 4 => b)

def tailTarget : Fin 16 → Color :=
  Fin.addCases (motive := fun _ => Color) (pairTarget 2 3) (pairTarget 4 5)

def orbitTarget : Fin 24 → Color :=
  Fin.addCases (motive := fun _ => Color) (pairTarget 0 1) tailTarget

/-- The last phases each sort one pair of faces. -/
def pairSorter : List (Equiv.Perm (Fin 8 → Color)) :=
  colorNetwork split8to4

/-- The 16-wire group first separates into two pairs of faces. -/
def tailSorter : List (Equiv.Perm (Fin 16 → Color)) :=
  colorNetwork (C := Color) split16to8 ++ pairSorter.map (onLeft (m := 8)) ++
    pairSorter.map (onRight (n := 8))

/-- The abstract wire schedule consists of 24 + 16 + 3 * 7 stages. -/
def permnet61 : List (Equiv.Perm (Fin 24 → Color)) :=
  colorNetwork (C := Color) split24to8 ++ pairSorter.map (onLeft (m := 16)) ++
    tailSorter.map (onRight (n := 8))

theorem permnet61_stage_count : permnet61.length = 61 := by decide

private theorem constant_sorted {n : ℕ} (c : Color) (q : Fin n → Color)
    (hq : Reorders (fun _ => c) q) : CanSolve [] (fun _ => c) q := by
  obtain ⟨_, rfl⟩ := hq
  exact ⟨[], List.Sublist.slnil, rfl⟩

theorem pairNetwork_correct (split : List (List (Fin 8 × Fin 8)))
    (hcheck : ∀ x : BitVec 8, x.cpop.toNat = 4 → CanSolve (bitNetwork split) (15 : BitVec 8) x) (a b : Color) (hab : a ≠ b) (q : Fin 8 → Color)
    (hq : Reorders (pairTarget a b) q) : CanSolve (colorNetwork split) (pairTarget a b) q := by
  let flag := fun c : Color => decide (c = a)
  have hl (i : Fin 4) : flag ((fun _ : Fin 4 => a) i) = true := by simp [flag]
  have hr (i : Fin 4) : flag ((fun _ : Fin 4 => b) i) = false := by simp [flag, hab.symm]
  have hc : ∀ x : BitVec 8,
      x.cpop.toNat = (pack (flag ∘ pairTarget a b)).cpop.toNat →
      CanSolve (bitNetwork split) (pack (flag ∘ pairTarget a b)) x := by
    have hmask : pack (flag ∘ pairTarget a b) = (15 : BitVec 8) :=
      (pack_partition _ _ flag hl hr).trans (by decide)
    rw [hmask]
    exact hcheck
  have h := sort_of_split (fun _ : Fin 4 => a) (fun _ : Fin 4 => b) flag hl hr
    split [] [] hc (constant_sorted a) (constant_sorted b) q hq
  simpa [pairTarget] using h

private theorem pairSorter_correct (a b : Color) (hab : a ≠ b) (q : Fin 8 → Color)
    (hq : Reorders (pairTarget a b) q) : CanSolve pairSorter (pairTarget a b) q :=
  pairNetwork_correct split8to4 split8to4_correct a b hab q hq

private theorem tailSorter_correct (q : Fin 16 → Color) (hq : Reorders tailTarget q) :
    CanSolve tailSorter tailTarget q := by
  let flag := fun c : Color => decide (c = 2 ∨ c = 3)
  have hl : ∀ i : Fin 8, flag (pairTarget 2 3 i) = true := by
    intro i
    fin_cases i <;> decide
  have hr : ∀ i : Fin 8, flag (pairTarget 4 5 i) = false := by
    intro i
    fin_cases i <;> decide
  have hc : ∀ x : BitVec 16,
      x.cpop.toNat = (pack (flag ∘ tailTarget)).cpop.toNat →
      CanSolve (bitNetwork split16to8) (pack (flag ∘ tailTarget)) x := by
    have hmask : pack (flag ∘ tailTarget) = (255 : BitVec 16) :=
      (pack_partition _ _ flag hl hr).trans (by decide)
    rw [hmask]
    exact split16to8_correct
  exact sort_of_split _ _ flag hl hr split16to8 pairSorter pairSorter hc
    (pairSorter_correct 2 3 (by decide)) (pairSorter_correct 4 5 (by decide)) q hq

/-- The 61-stage schedule selectively sorts every rearrangement of four
stickers of each of six colors. -/
theorem permnet61_sorts (q : Fin 24 → Color) (hq : Reorders orbitTarget q) :
    CanSolve permnet61 orbitTarget q := by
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
  exact sort_of_split _ _ flag hl hr split24to8 pairSorter tailSorter hc
    (pairSorter_correct 0 1 (by decide)) tailSorter_correct q hq

end Rubik.Network
