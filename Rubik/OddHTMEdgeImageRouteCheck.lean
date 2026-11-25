module

public import Rubik.OddHTMEdgeImagePlanes
public import Rubik.OddHTMRoutedPhaseRawColumns
import Mathlib.Tactic

/-! Check the action of a route on whole image planes, so the 40,320 wire
indices need no individual coordinate tests. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network

private theorem stateInBounds (s : BitRouteStage) {width i : Nat} (within : i < width)
    (bounded : s.lower <<< s.distance < 2 ^ width) : s.pull i < width := by
  unfold BitRouteStage.pull
  split
  · rename_i lower
    by_contra! outside
    have clear := Nat.testBit_lt_two_pow (bounded.trans_le (Nat.pow_le_pow_right (by decide) outside))
    simp [Nat.testBit_shiftLeft, show s.distance ≤ i + s.distance by omega, lower] at clear
  · split <;> omega

private theorem wireInBounds {stages : List BitRouteStage}
    (bounds : ∀ s ∈ stages, s.lower <<< s.distance < 2 ^ 40320)
    {e : Nat} (within : e < 40320) : routeIndex stages e < 40320 := by
  induction stages with
  | nil => exact within
  | cons s rest ih =>
    change s.pull (routeIndex rest e) < 40320
    exact stateInBounds s (ih fun t ht => bounds t (List.mem_cons_of_mem _ ht)) (bounds s List.mem_cons_self)

def RawColumnRoute.checkStages (route : RawColumnRoute) : Bool :=
  route.stages.all fun s => s.valid && decide (s.lower <<< s.distance < 2 ^ 40320)

def RawColumnRoute.checkImageAction (route : RawColumnRoute) (planes : ImagePlanes 8)
    (source : Fin 8 → Fin 8 → Fin 8 × Fin 8) : Bool :=
  (List.finRange 8).all fun j =>
    (List.finRange 8).all fun a =>
      let before := source j a
      route.apply (planes j a) == planes before.1 before.2

/-- The intended action may move, relabel, or exchange the two image indices. -/
theorem RawColumnRoute.valid_of_imageAction {route : RawColumnRoute} {planes : ImagePlanes 8}
    {source : Fin 8 → Fin 8 → Fin 8 × Fin 8} {effect : Equiv.Perm (Fin 8) → Equiv.Perm (Fin 8)}
    (sound : planes.Sound)
    (expected : ∀ p j a, effect p j = a ↔ p (source j a).1 = (source j a).2)
    (stages : route.checkStages = true)
    (checked : route.checkImageAction planes source = true) :
    route.Valid (fun e => (permIndex 8) (effect ((permIndex 8).symm e))) := by
  have stageOK (s : BitRouteStage) (mem : s ∈ route.stages) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp stages s mem)
  let valid := fun s m => (stageOK s m).1
  have bounds (s : BitRouteStage) (m : s ∈ route.stages) : s.lower <<< s.distance < 2 ^ 40320 :=
    of_decide_eq_true (stageOK s m).2
  refine ⟨valid, bounds, ?_⟩
  intro e
  let r : Fin (Nat.factorial 8) := ⟨routeIndex route.stages e.val, wireInBounds bounds e.isLt⟩
  let p := (permIndex 8).symm (e : Fin (Nat.factorial 8))
  let q := (permIndex 8).symm r
  have er : ((permIndex 8) q).val = routeIndex route.stages e.val :=
    congrArg Fin.val ((permIndex 8).apply_symm_apply r)
  have ep : ((permIndex 8) p).val = e.val :=
    congrArg Fin.val ((permIndex 8).apply_symm_apply (e : Fin (Nat.factorial 8)))
  have same : q = effect p := by
    apply Equiv.ext
    intro j
    let a := effect p j
    have mask := beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp checked j (List.mem_finRange j)) a (List.mem_finRange a))
    have action := congrArg (fun bits : Nat => bits.testBit e.val) mask
    have step := applyRowsRoute_testBit 40320 1 route.stages valid bounds (planes j a)
      0 e.val (by decide) e.isLt
    have pull : (route.apply (planes j a)).testBit e.val =
        (planes j a).testBit (routeIndex route.stages e.val) := by
      simpa only [RawColumnRoute.apply, Nat.mul_zero, Nat.zero_add] using step
    change (route.apply (planes j a)).testBit e.val =
      (planes (source j a).1 (source j a).2).testBit e.val at action
    rw [pull, ← er, ← ep, sound, sound] at action
    rw [decide_eq_true ((expected p j a).mp rfl)] at action
    exact of_decide_eq_true action
  exact er.symm.trans (congrArg (fun u => ((permIndex 8) u).val) same)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
