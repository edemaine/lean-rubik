module

public import Rubik.CubeCounting
public import Rubik.Permnet61Color
import Mathlib.Tactic

/-! An orbit with four stickers of each color has the paper's multinomial
number of distinguishable color arrangements. -/

@[expose] public section

namespace Rubik.Network

open scoped BigOperators

abbrev Arrangements {n : ℕ} {C : Type*} (target : Fin n → C) :=
  {q : Fin n → C // Reorders target q}

def arrangementOf {n : ℕ} {C : Type*} (target : Fin n → C) (p : Equiv.Perm (Fin n)) :
    Arrangements target :=
  ⟨target ∘ p, p, rfl⟩

abbrev ColorPreserving {P C : Type*} (target : P → C) :=
  {p : Equiv.Perm P // ∀ i, target (p i) = target i}

def colorPreservingEquiv {P C : Type*} (target : P → C) :
    ColorPreserving target ≃ (∀ c : C, Equiv.Perm {i : P // target i = c}) where
  toFun p c := Equiv.subtypeEquiv p.val (fun i => by rw [p.property i])
  invFun family := ⟨Equiv.ofFiberEquiv family, Equiv.ofFiberEquiv_map family⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv family := by
    funext c
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    apply Subtype.ext
    rfl

noncomputable def arrangementFiberEquiv {n : ℕ} {C : Type*} (target : Fin n → C)
    (q : Arrangements target) :
    {p : Equiv.Perm (Fin n) // arrangementOf target p = q} ≃ ColorPreserving target := by
  let base := q.property.choose
  have hbase : q.val = target ∘ base := q.property.choose_spec
  refine
    { toFun := fun p => ⟨base.symm.trans p.val, ?_⟩
      invFun := fun p => ⟨base.trans p.val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i
    have he := congrFun (congrArg Subtype.val p.property) (base.symm i)
    change target (p.val (base.symm i)) = q.val (base.symm i) at he
    rw [hbase, Function.comp_apply, base.apply_symm_apply] at he
    exact he
  · apply Subtype.ext
    funext i
    change target (p.val (base i)) = q.val i
    rw [hbase, Function.comp_apply, p.property]
  · intro p
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change p.val (base.symm (base i)) = p.val i
    rw [base.symm_apply_apply]
  · intro p
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change p.val (base (base.symm i)) = p.val i
    rw [base.apply_symm_apply]

private theorem card_perm_nat (P : Type*) [Fintype P] [DecidableEq P] :
    Nat.card (Equiv.Perm P) = (Fintype.card P).factorial := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]

private theorem orbitTarget_fiber (c : Color) :
    Fintype.card {i : Fin 24 // orbitTarget i = c} = 4 := by
  fin_cases c <;> decide

/-- The number of 24-wire colorings obtained by reordering the six colors
with four occurrences each. -/
theorem card_orbit_arrangements : Nat.card (Arrangements orbitTarget) = orbitColorCount := by
  classical
  let := Fintype.ofFinite (Arrangements orbitTarget)
  let f := arrangementOf orbitTarget
  have hs : Nat.card (ColorPreserving orbitTarget) = Nat.factorial 4 ^ 6 := by
    rw [Nat.card_congr (colorPreservingEquiv orbitTarget), Nat.card_pi]
    simp_rw [card_perm_nat, orbitTarget_fiber]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hn : Nat.factorial 24 = Nat.card (Arrangements orbitTarget) * (Nat.factorial 4 ^ 6) := by
    calc
      _ = Nat.card (Equiv.Perm (Fin 24)) := by rw [card_perm_nat, Fintype.card_fin]
      _ = _ := by
        rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
        calc
          _ = ∑ _q : Arrangements orbitTarget, Nat.factorial 4 ^ 6 := by
            refine Finset.sum_congr rfl ?_
            intro q _
            exact (Nat.card_congr (arrangementFiberEquiv orbitTarget q)).trans hs
          _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
            rfl
  unfold orbitColorCount
  rw [hn, Nat.mul_div_cancel _ (by decide : 0 < Nat.factorial 4 ^ 6)]

end Rubik.Network
