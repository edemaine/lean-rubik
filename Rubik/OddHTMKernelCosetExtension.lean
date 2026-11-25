module

public import Rubik.OddHTMSymmetry
public import Rubik.OddHTMVerify
public import Rubik.OddHTMKernelCosetRows
import Mathlib.Tactic

/-! A shorter coset bound can be reused after appending turns to its representative. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

/-- Prepend the inverse of the added turns to an existing solution. -/
theorem solvedBy_after_turns {budget : Nat} {g : PositionPerm} (solved : SolvedBy budget g)
    (suffix : List Turn) : SolvedBy (budget + suffix.length) (eval action suffix * g) := by
  obtain ⟨w, hw, solve⟩ := solved
  refine ⟨undo inverseTurn suffix ++ w, ?_, ?_⟩
  · rw [List.length_append, undo_length, Nat.add_comm suffix.length]
    exact Nat.add_le_add_right hw _
  · rw [eval_append, eval_undo action inverseTurn inverseTurn_action, mul_assoc,
      ← mul_assoc (eval action suffix)⁻¹, inv_mul_cancel, one_mul, solve]

theorem solvedBy_of_coset_extension {base suffix : List Turn} {budget : Nat}
    (solve : ∀ p ∈ cubeGroup, phaseOne p = phaseOne (eval action base) → SolvedBy budget p)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action (base ++ suffix))) :
    SolvedBy (budget + suffix.length) g := by
  let p := (eval action suffix)⁻¹ * g
  have hp : p ∈ cubeGroup := mul_mem (inv_mem (word_mem_cubeGroup suffix)) reachable
  have hc : phaseOne p = phaseOne (eval action base) := by
    have h := phaseOne_eq_iff.mp phase
    rw [eval_append, mul_inv_rev, mul_assoc] at h
    exact phaseOne_eq_iff.mpr h
  simpa only [p, mul_inv_cancel_left] using solvedBy_after_turns (solve p hp hc) suffix

open CosetBitmap PairedBitmap.Routed

/-- A prefix certificate can leave specified positions to be solved after the added turns. -/
theorem solvedBy_of_coset_extension_with_repairs {base suffix : List Turn} {budget : Nat}
    (holes : Fin 40320 → Nat)
    (rows : ∀ c, CosetRowSound (eval action base) budget c (physicalBits ^^^ holes c))
    (repairs : ∀ q : preservedPhase, let k := PairedPhaseTwo.coords q
      (holes k.1).testBit (bitIndex k.2.1 k.2.2) = true →
      SolvedBy (budget + suffix.length) (eval action (base ++ suffix) * q.val))
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action (base ++ suffix))) :
    SolvedBy (budget + suffix.length) g := by
  apply solvedBy_of_coset_coverage (wordPosition (base ++ suffix)) _ reachable phase
  intro offset
  let q := offset⁻¹
  let k := PairedPhaseTwo.coords q
  refine ⟨offset.property.2, ?_⟩
  change SolvedBy (budget + suffix.length) (eval action (base ++ suffix) * q.val)
  cases mark : (holes k.1).testBit (bitIndex k.2.1 k.2.2)
  · have good : (physicalBits ^^^ holes k.1).testBit (bitIndex k.2.1 k.2.2) = true := by
      simp only [Nat.testBit_xor, physicalBits_marked, mark, Bool.xor_false]
    have ordinary : SolvedBy budget (eval action base * q.val) := by
      simpa only [Subgroup.coe_inv, inv_inv] using (rows k.1 q rfl good).2
    rw [eval_append, mul_assoc]
    exact solvedBy_after_turns ordinary suffix
  · exact repairs q mark

end Rubik.Cube.Odd.HTM
