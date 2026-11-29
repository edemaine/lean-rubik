module

public import Rubik.NetworkColor
import Mathlib.Tactic

/-! Routing through stages in which both options can move the input. -/

@[expose] public section

namespace Rubik.TwoOptionNetwork

/-- At each stage choose one of its two actions. -/
def Routes {S : Type*} : List (Bool → Equiv.Perm S) → S → S → Prop
  | [], input, target => input = target
  | stage :: tail, input, target => ∃ b, Routes tail (stage b input) target

/-- Enumerate inputs that reach the target by running the stages backwards. -/
def predecessors {S : Type*} : List (Bool → Equiv.Perm S) → S → List S
  | [], target => [target]
  | stage :: tail, target =>
    (predecessors tail target).flatMap fun next => [(stage false).symm next, (stage true).symm next]

theorem mem_predecessors {S : Type*} (stages : List (Bool → Equiv.Perm S)) (input target : S) :
    input ∈ predecessors stages target ↔ Routes stages input target := by
  induction stages generalizing input with
  | nil => simp [predecessors, Routes]
  | cons stage tail ih =>
    simp only [predecessors, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Routes]
    constructor
    · rintro ⟨next, hn, h | h⟩
      · refine ⟨false, (ih _).mp ?_⟩
        rwa [h, Equiv.apply_symm_apply]
      · refine ⟨true, (ih _).mp ?_⟩
        rwa [h, Equiv.apply_symm_apply]
    · rintro ⟨b, h⟩
      refine ⟨stage b input, (ih _).mpr h, ?_⟩
      cases b
      · exact Or.inl ((stage false).symm_apply_apply _).symm
      · exact Or.inr ((stage true).symm_apply_apply _).symm

/-- A choice word routes the original labels whenever its projection routes. -/
theorem Routes.lift {A B T : Type*} (optionsA : T → Bool → Equiv.Perm A)
    (optionsB : T → Bool → Equiv.Perm B) (project : A → B)
    (commutes : ∀ stage b x, project (optionsA stage b x) = optionsB stage b (project x))
    (stages : List T) (input : A) (target : B)
    (h : Routes (stages.map optionsB) (project input) target) :
    ∃ result, Routes (stages.map optionsA) input result ∧ project result = target := by
  induction stages generalizing input with
  | nil => exact ⟨input, rfl, h⟩
  | cons stage tail ih =>
    obtain ⟨b, hb⟩ := h
    have hnext : Routes (tail.map optionsB) (project (optionsA stage b input)) target := by
      rw [commutes]
      exact hb
    obtain ⟨result, hroute, hout⟩ := ih _ hnext
    exact ⟨result, ⟨b, hroute⟩, hout⟩

end Rubik.TwoOptionNetwork
