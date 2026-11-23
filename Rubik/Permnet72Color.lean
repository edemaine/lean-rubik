module

public import Rubik.Permnet61Color
public import Rubik.Permnet72
import Mathlib.Tactic

/-! The three phases of permnet72 solve a full 24-wire color orbit. -/

@[expose] public section

namespace Rubik.Network

def tripleTarget (a b c : Color) : Fin 12 → Color :=
  Fin.addCases (motive := fun _ => Color) (fun _ : Fin 4 => a) (pairTarget b c)

def permnet72Target : Fin 24 → Color :=
  Fin.addCases (motive := fun _ => Color) (tripleTarget 0 1 2) (tripleTarget 3 4 5)

def tripleSorter : List (Equiv.Perm (Fin 12 → Color)) :=
  colorNetwork split12to4

def permnet72 : List (Equiv.Perm (Fin 24 → Color)) :=
  colorNetwork (C := Color) split24to12 ++ tripleSorter.map (onLeft (m := 12)) ++
    tripleSorter.map (onRight (n := 12))

theorem permnet72_stage_count : permnet72.length = 72 := by decide

private theorem tripleTarget_colors (a b c : Color) (i : Fin 12) :
    tripleTarget a b c i = a ∨ tripleTarget a b c i = b ∨ tripleTarget a b c i = c := by
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

theorem tripleNetwork_correct (stages : List (List (Fin 12 × Fin 12)))
    (hcorrect : ∀ x y : BitVec 12, x.cpop.toNat = 4 → y.cpop.toNat = 4 →
      x &&& y = 0 → CanSolve (pairNetwork stages) ((15 : BitVec 12), (240 : BitVec 12)) (x, y))
    (a b c : Color) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (q : Fin 12 → Color) (hq : Reorders (tripleTarget a b c) q) :
    CanSolve (colorNetwork stages) (tripleTarget a b c) q := by
  let first := fun x : Color => decide (x = a)
  let second := fun x : Color => decide (x = b)
  have hf : pack (first ∘ tripleTarget a b c) = (15 : BitVec 12) := by
    have he : first ∘ tripleTarget a b c = fun i : Fin 12 => decide (i.val < 4) := by
      funext i
      fin_cases i <;>
        simp [first, tripleTarget, pairTarget, Fin.addCases, hab.symm, hac.symm]
    rw [he]
    decide
  have hs : pack (second ∘ tripleTarget a b c) = (240 : BitVec 12) := by
    have he : second ∘ tripleTarget a b c = fun i : Fin 12 => decide (4 ≤ i.val ∧ i.val < 8) := by
      funext i
      fin_cases i <;>
        simp [second, tripleTarget, pairTarget, Fin.addCases, hab, hbc.symm]
    rw [he]
    decide
  have hfa := (hq.cpop_pack first).trans (congrArg (fun x : BitVec 12 => x.cpop.toNat) hf)
  have hsa := (hq.cpop_pack second).trans (congrArg (fun x : BitVec 12 => x.cpop.toNat) hs)
  have hdisj : pack (first ∘ q) &&& pack (second ∘ q) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, getLsbD_pack (first ∘ q) ⟨i, hi⟩,
      getLsbD_pack (second ∘ q) ⟨i, hi⟩]
    by_cases h : q ⟨i, hi⟩ = a
    · simp [first, second, h, hab]
    · simp [first, h]
  obtain ⟨r, hroute, hfirst, hsecond⟩ :=
    lift_ternary_routing first second stages q _
      (hcorrect _ _ hfa hsa hdisj)
  obtain ⟨p, hp⟩ := hq.trans (color_routing_reorders stages hroute)
  have hr : r = tripleTarget a b c := by
    funext i
    have ha' : first (r i) = first (tripleTarget a b c i) := by
      have hh := hfirst i
      rw [← hf, getLsbD_pack] at hh
      exact hh
    have hb' : second (r i) = second (tripleTarget a b c i) := by
      have hh := hsecond i
      rw [← hs, getLsbD_pack] at hh
      exact hh
    rw [hp, Function.comp_apply] at ha' hb' ⊢
    rcases tripleTarget_colors a b c (p i) with h₁ | h₁ | h₁ <;>
      rcases tripleTarget_colors a b c i with h₂ | h₂ | h₂ <;>
      simp_all [first, second]
  simpa only [hr] using hroute

/-- The 72-stage schedule selectively sorts every rearrangement of four
stickers of each of six colors. -/
theorem permnet72_sorts (q : Fin 24 → Color) (hq : Reorders permnet72Target q) :
    CanSolve permnet72 permnet72Target q := by
  let flag := fun c : Color => decide (c.val < 3)
  have hl : ∀ i : Fin 12, flag (tripleTarget 0 1 2 i) = true := by
    intro i
    fin_cases i <;> decide
  have hr : ∀ i : Fin 12, flag (tripleTarget 3 4 5 i) = false := by
    intro i
    fin_cases i <;> decide
  have hc : ∀ x : BitVec 24,
      x.cpop.toNat = (pack (flag ∘ permnet72Target)).cpop.toNat →
      CanSolve (bitNetwork split24to12) (pack (flag ∘ permnet72Target)) x := by
    have hm : pack (flag ∘ permnet72Target) = (4095 : BitVec 24) :=
      (pack_partition _ _ flag hl hr).trans (by decide)
    rw [hm]
    exact split24to12_correct
  exact sort_of_split _ _ flag hl hr split24to12 tripleSorter tripleSorter hc
    (tripleNetwork_correct _ split12to4_correct 0 1 2 (by decide) (by decide) (by decide))
    (tripleNetwork_correct _ split12to4_correct 3 4 5 (by decide) (by decide) (by decide)) q hq

end Rubik.Network
