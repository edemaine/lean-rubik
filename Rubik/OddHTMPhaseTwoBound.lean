module

public import Rubik.OddHTMRowParallel
public import Rubik.OddHTMVerify
public meta import Rubik.OddHTMRowParallel
public meta import Rubik.OddHTMRowBitmap
public meta import RubikKernel.RowParallel
public meta import RubikKernel.RowBitmap
import Mathlib.Tactic

/-! The phase-two subgroup can be checked by growing a bitmap from the
identity, one move at each layer. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

def checkPhaseTwoBound (k : Nat) : Bool :=
  let seed := rowSingleton (rowCoords (1 : preservedPhase))
  fullRows (parallelRowPasses phaseTwoRowPulls seed k)

theorem checkPhaseTwoBound_sound {k : Nat} (h : checkPhaseTwoBound k = true)
    (g : preservedPhase) : SolvedBy k g.val := by
  have hhit : CosetHit 1 0 (1 : preservedPhase).val := by
    refine cosetHit_iff.mpr ⟨(1 : preservedPhase).property.2, [], by simp, ?_⟩
    simp
  have hseed := rowSingleton_sound 1 0 (1 : preservedPhase) hhit
  have hpass := parallelRowPasses_sound hseed k
  rw [Nat.zero_add] at hpass
  have hg := (fullRows_coset hpass h g⁻¹).2
  simpa only [Subgroup.coe_inv, inv_inv, one_mul] using hg

/-- An entry path of length at most two certifies the whole coset at
depth twenty. The same path takes every member into phase two. -/
theorem solvedBy_twenty_of_short_entry_checked (h : checkPhaseTwoBound 18 = true)
    (p g : cubeGroup) (entry : List Turn)
    (hlen : entry.length ≤ 2) (hphase : phaseOne g.val = phaseOne p.val)
    (hentry : phaseOne (eval action entry * p.val) = phaseOne 1) :
    SolvedBy 20 g.val := by
  have h₁ : p.val⁻¹ * g.val ∈ phaseStabilizer := phaseOne_eq_iff.mp hphase
  have h₂ : eval action entry * p.val ∈ phaseStabilizer := phaseOne_solved_iff.mp hentry
  have h₃ : eval action entry * g.val ∈ phaseStabilizer := by
    have h := phaseStabilizer.mul_mem h₂ h₁
    rwa [mul_assoc, mul_inv_cancel_left] at h
  let hit : preservedPhase := ⟨eval action entry * g.val,
    cubeGroup.mul_mem (word_mem_cubeGroup entry) g.property, h₃⟩
  obtain ⟨tail, htail, hsolve⟩ := checkPhaseTwoBound_sound h hit
  refine ⟨entry ++ tail, by simp only [List.length_append]; omega, ?_⟩
  rw [eval_append, mul_assoc]
  exact hsolve

end Rubik.Cube.Odd.HTM
