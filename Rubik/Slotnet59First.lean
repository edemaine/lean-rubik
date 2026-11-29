module

public import Rubik.Slotnet59Pairs
import Mathlib.Tactic

/-! Reduce the 38-stage split into three groups to coverage of disjoint
eight-bit masks on 24 wires. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open Network TwoOptionNetwork

def firstStages : List OneTurnStage := stages.take 38

theorem firstStages_length : firstStages.length = 38 := by decide

def ternaryOption (stage : OneTurnStage) (b : Bool) : Equiv.Perm (BitVec 24 × BitVec 24) :=
  (binaryOption stage b).prodCongr (binaryOption stage b)

def firstMask (c : Color) : Bool := c.val / 2 == 0

def secondMask (c : Color) : Bool := c.val / 2 == 1

def groupChoices (q : Fin 24 → Color) : BitVec 24 × BitVec 24 :=
  (pack (firstMask ∘ q), pack (secondMask ∘ q))

def groupTarget : BitVec 24 × BitVec 24 := (groupMask 0 255, groupMask 1 255)

/-- A finite coverage obligation for the first phase. The third group is
determined by the wires belonging to neither of the first two groups. -/
def FirstCover : Prop :=
  ∀ a b : BitVec 24, a.cpop.toNat = 8 → b.cpop.toNat = 8 → a &&& b = 0 →
    Routes (firstStages.map ternaryOption) (a, b) groupTarget

private theorem disjoint_groupChoices (q : Fin 24 → Color) :
    (groupChoices q).1 &&& (groupChoices q).2 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 24 := ⟨i, hi⟩
  change (pack (firstMask ∘ q) &&& pack (secondMask ∘ q)).getLsbD j.val =
    (0 : BitVec 24).getLsbD j.val
  rw [BitVec.getLsbD_and, getLsbD_pack, getLsbD_pack]
  by_cases he : (q j).val / 2 = 0
  · simp [firstMask, secondMask, he]
  · simp [firstMask, he]

/-- A certificate of ternary coverage gives a choice of physical options for
any reachable coloring of the orbit. It keeps the two marked groups in the
first and second blocks of eight wires. -/
theorem first_routes_coloring (cover : FirstCover) (input : Fin 24 → Color)
    (hinput : Reorders orbitTarget input) :
    ∃ result, Routes (firstStages.map colorOption) input result ∧ groupChoices result = groupTarget := by
  have h₀ := hinput.cpop_pack firstMask
  have h₁ := hinput.cpop_pack secondMask
  have hx : (pack (firstMask ∘ orbitTarget)).cpop.toNat = 8 := by decide +kernel
  have hy : (pack (secondMask ∘ orbitTarget)).cpop.toNat = 8 := by decide +kernel
  apply Routes.lift colorOption ternaryOption groupChoices
  · intro stage b q
    apply Prod.ext
    · exact packing_commutes firstMask (optionSwaps stage b) q
    · exact packing_commutes secondMask (optionSwaps stage b) q
  · exact cover _ _ (h₀.trans hx) (h₁.trans hy) (disjoint_groupChoices input)

end Rubik.Cube.Slotnet59
