module

public import Rubik.OddHTMRoutedPhaseRawColumns
public import Rubik.OddHTMKernelCosetSymmetry
import Mathlib.Tactic

/-! Raw column routes compose along a saved subgroup word. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo

def RawColumnRoute.compose (outer inner : RawColumnRoute) : RawColumnRoute :=
  ⟨outer.stages ++ inner.stages⟩

theorem RawColumnRoute.Valid.compose {outer inner : RawColumnRoute}
    {f g : Fin 40320 → Fin 40320} (ho : outer.Valid f) (hi : inner.Valid g) :
    (outer.compose inner).Valid (f ∘ g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s used
    exact (List.mem_append.mp used).elim (ho.valid s) (hi.valid s)
  · intro s used
    exact (List.mem_append.mp used).elim (ho.bounds s) (hi.bounds s)
  · intro e
    change routeIndex (outer.stages ++ inner.stages) e.val = _
    have split : routeIndex (outer.stages ++ inner.stages) e.val =
        routeIndex outer.stages (routeIndex inner.stages e.val) := by
      simp only [routeIndex, List.foldr_append]
    rw [split, hi.pull, ho.pull]
    rfl

theorem rawEdgeMul_mul (a b : preservedPhase) :
    rawEdgeMul (a * b) = rawEdgeMul a ∘ rawEdgeMul b := by
  funext e
  simp only [rawEdgeMul, Function.comp_apply, Equiv.symm_apply_apply, map_mul, mul_assoc]
  rfl

theorem rawEdgeMul_one : rawEdgeMul 1 = id := by
  funext e
  simp only [rawEdgeMul, map_one, one_mul, id_eq]
  exact (permIndex 8).apply_symm_apply (e : Fin (Nat.factorial 8))

def rawPhaseRouteWord (move : Fin 10 → RawColumnRoute) (word : List (Fin 10)) : RawColumnRoute :=
  word.foldr (fun t suffix => (move t).compose suffix) ⟨[]⟩

theorem rawPhaseRouteWord_valid {moves : Fin 10 → RawColumnRoute}
    (valid : ∀ t, (moves t).Valid (rawEdgeMul (recordedInverse t))) (word : List (Fin 10)) :
    (rawPhaseRouteWord moves word).Valid (rawEdgeMul (routedPhaseWord word)) := by
  induction word with
  | nil =>
    change (⟨[]⟩ : RawColumnRoute).Valid (rawEdgeMul 1)
    rw [rawEdgeMul_one]
    exact ⟨fun _ m => (List.not_mem_nil m).elim, fun _ m => (List.not_mem_nil m).elim,
      fun _ => rfl⟩
  | cons t rest ih =>
    change ((moves t).compose (rawPhaseRouteWord moves rest)).Valid
      (rawEdgeMul (recordedInverse t * routedPhaseWord rest))
    rw [rawEdgeMul_mul]
    exact (valid t).compose ih

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
