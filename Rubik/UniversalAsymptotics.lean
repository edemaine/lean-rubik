module

public import Rubik.Universal
public import Rubik.Asymptotics
import Mathlib.Tactic

/-! The leading-term transfer from local schedules to global move bounds (Lemma 5). -/

@[expose] public section

namespace Rubik.RectangleStage

open Filter

/-- On a square of center orbits of side `m`, a universal schedule with at most
`L` stages of column cost at most two has leading factor `L / 2` at cube side
length `2 * (m + 1)`. The action of each rectangle is a hypothesis supplied by
the puzzle geometry. -/
theorem universal_asymptotic {M Q C : ℕ → Type*}
    (grid : ∀ m : ℕ, Grid (M m) (Q m) (C m) (Fin m) (Fin m))
    (stages : ∀ m : ℕ, List (RectangleStage (grid m))) (L fixed rowCost : ℕ)
    (hlen : ∀ m, (stages m).length ≤ L)
    (hcost : ∀ m, ∀ s ∈ stages m,
      s.fixed ≤ fixed ∧ s.rowCost ≤ rowCost ∧ s.columnCost ≤ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (q : Q m) (target : Fin m → Fin m → C m),
      (∀ i j, ∃ mask : ℕ → Bool,
        executeSelected (stages m) mask ((grid m).cell q i j) = target i j) →
      ∃ word : List (M m), (∀ i j, (grid m).cell ((grid m).execute word q) i j = target i j) ∧
        (word.length : ℝ) ≤ ((L : ℝ) / 2 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (stageBudget_eventually L fixed rowCost 2 ε hε)
  refine eventually_atTop.mpr ⟨N, fun m hm q target hselect => ?_⟩
  have ⟨hw, hb⟩ := hN (m + 1) (by omega)
  let w := stripWidth ((m + 1 : ℕ) : ℝ)
  obtain ⟨word, hsolve, hlength⟩ :=
    solve_of_universal (stages m) w hw q target hselect fixed rowCost 2 (hcost m)
  refine ⟨word, hsolve, ?_⟩
  have hn : word.length ≤ L * (((m + 1) / w + 1) *
      (2 * (m + 1) + (fixed + rowCost * w) * 2 ^ w)) := by
    refine hlength.trans ?_
    gcongr <;> first | exact hlen m | omega
  have hcast : (word.length : ℝ) ≤ _ := Nat.cast_le.mpr hn
  refine hcast.trans ?_
  convert hb using 1
  push_cast
  ring

end Rubik.RectangleStage
