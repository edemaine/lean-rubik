module

public import Rubik.Slotnet61SelectorLayout
public import Rubik.WordRangeFill
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Initialize the unset ranks and the fixed candidate ranks. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.RankSetup

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters

abbrev unsetBank (i : Fin 5) : Fin 10 := Fin.castAdd 5 i
abbrev fixedBank (i : Fin 5) : Fin 10 := Fin.natAdd 5 i

def code : Code .standard 10 :=
  .seq (WordRangeFill.code.rename unsetBank) (WordRangeFill.code.rename fixedBank)

def registers (origin m : ℕ) : Fin 10 → ℕ :=
  Fin.append ![origin + 3 * m, origin + 4 * m, letters, 0, 1]
    ![origin + 4 * m, cacheStart origin m, 0, 1, 1]

/-- Fill both rank regions from their sizes and addresses. -/
theorem exec {w m origin : ℕ} (x : Data 10) (hreg : x.regs = registers origin m)
    (hf : Fits w (cacheStart origin m)) :
    ∃ y, ExecWithin w code x y (5 * m + 5 * letters + 4) ∧
      (∀ j : Fin m, y.mem (origin + 3 * m + j.val) = letters) ∧
      (∀ k : Fin letters, y.mem (origin + 4 * m + k.val) = k.val) ∧
      ∀ a, a < origin + 3 * m ∨ cacheStart origin m ≤ a → y.mem a = x.mem a := by
  let a := origin + 3 * m
  let b := origin + 4 * m
  have hab : a + m = b := by dsimp [a, b]; omega
  have hbc : b + letters = cacheStart origin m := rfl
  have hL : (x.comap unsetBank).regs = ![a, b, letters, 0, 1] := by
    funext i
    change x.regs (unsetBank i) = _
    rw [hreg]
    exact Fin.append_left _ _ i
  have hR : (x.comap fixedBank).regs = ![b, cacheStart origin m, 0, 1, 1] := by
    funext i
    change x.regs (fixedBank i) = _
    rw [hreg]
    exact Fin.append_right _ _ i
  have hletters : Fits w letters := hf.of_le (by rw [← hbc]; exact Nat.le_add_left ..)
  have hbFit : Fits w (a + m) := hf.of_le (by rw [hab, ← hbc]; exact Nat.le_add_right ..)
  obtain ⟨t, ht, ⟨htL, htF⟩, htreg⟩ := ExecWithin.rename_post (Fin.castAdd_injective 5 5)
    (WordRangeFill.exec (n := m) (base := a) (first := letters) (delta := 0) (x.comap unsetBank)
      (by rw [hL]; rfl) (by rw [hL, hab]; rfl) (by rw [hL]; rfl) (by rw [hL]; rfl)
      (by rw [hL]; rfl) hbFit (by simpa only [Nat.mul_zero, Nat.add_zero] using hletters))
  have hR' : (t.comap fixedBank).regs = ![b, cacheStart origin m, 0, 1, 1] := by
    rw [← hR]
    funext i
    change t.regs (fixedBank i) = x.regs (fixedBank i)
    apply htreg
    intro j hj
    have he := congrArg Fin.val hj
    change j.val = 5 + i.val at he
    have := j.isLt
    omega
  obtain ⟨y, hy, ⟨hyR, hyF⟩, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 5 5)
    (WordRangeFill.exec (n := letters) (base := b) (first := 0) (delta := 1) (t.comap fixedBank)
      (by rw [hR']; rfl) (by rw [hR', hbc]; rfl) (by rw [hR']; rfl) (by rw [hR']; rfl)
      (by rw [hR']; rfl) (hbc.symm ▸ hf) (by simpa only [Nat.mul_one, Nat.zero_add] using hletters))
  refine ⟨y, (ht.seq hy).mono (by omega), ?_, ?_, ?_⟩
  · intro j
    have h₁ : a + j.val < b := by rw [← hab]; exact Nat.add_lt_add_left j.isLt _
    exact (hyF _ (.inl h₁)).trans (by simpa only [Data.comap, Nat.mul_zero, Nat.add_zero] using htL j.val j.isLt)
  · intro k
    simpa only [Data.comap, Nat.mul_one, Nat.zero_add] using hyR k.val k.isLt
  · intro loc hloc
    change loc < a ∨ cacheStart origin m ≤ loc at hloc
    have h₁ : loc < b ∨ b + letters ≤ loc := by rw [hbc]; omega
    have h₂ : loc < a ∨ a + m ≤ loc := by rw [hab]; omega
    exact (hyF loc h₁).trans (htF loc h₂)

end Rubik.Cube.Slotnet61.RankSetup
