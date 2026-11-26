module

public import Rubik.OddHTMRoutedPhaseFusedOrbit
public import Rubik.OddHTMRoutedPhaseImageCheckedRoutes
public import Rubik.OddHTMRoutedPhaseRawFastRoute
import Mathlib.Tactic

/-! A subgroup move and an axial predecessor can use one edge bitmap route. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false

attribute [local irreducible] edgeImagePlanes8 axialOuterEdgePerm recordedInverse

def moveOrbitImageSource (forward backward : Vector (Fin 8) 8) (invert : Bool)
    (position label : Fin 8) : Fin 8 × Fin 8 :=
  let source := orbitImageSource forward invert position label
  leftImageSource backward source.1 source.2

theorem RawColumnRoute.valid_of_moveOrbitImages {route : RawColumnRoute}
    {axis : Fin 16} {turn : Fin 10} {invert : Bool}
    {forward backward : Vector (Fin 8) 8}
    (hForward : forward = Vector.ofFn (axialOuterEdgePerm axis))
    (hBackward : backward = Vector.ofFn (edges (recordedInverse turn)).symm)
    (stages : route.checkStages = true)
    (checked : route.checkImageAction edgeImagePlanes8 (moveOrbitImageSource forward backward invert) = true) :
    route.Valid (orbitRawEdgePull axis invert ∘ rawEdgeMul (recordedInverse turn)) := by
  let s := axialOuterEdgePerm axis
  let m := edges (recordedInverse turn)
  let effect (p : Equiv.Perm (Fin 8)) := s⁻¹ * (if invert then (m * p)⁻¹ else m * p) * s
  have expected (p : Equiv.Perm (Fin 8)) (j a : Fin 8) :
      effect p j = a ↔ p (moveOrbitImageSource forward backward invert j a).1 =
        (moveOrbitImageSource forward backward invert j a).2 := by
    cases invert
    · change (s⁻¹ * (m * p) * s) j = a ↔ _
      simp only [moveOrbitImageSource, orbitImageSource, Bool.false_eq_true, ite_false,
        conjugateImageSource, leftImageSource, hForward, hBackward, Vector.getElem_ofFn, Fin.eta]
      change s.symm (m (p (s j))) = a ↔ p (s j) = m.symm (s a)
      rw [s.symm_apply_eq]
      exact m.eq_symm_apply.symm
    · change (s⁻¹ * (m * p)⁻¹ * s) j = a ↔ _
      simp only [moveOrbitImageSource, orbitImageSource, ite_true,
        conjugateImageSource, leftImageSource, hForward, hBackward, Vector.getElem_ofFn, Fin.eta]
      change s.symm ((m * p).symm (s j)) = a ↔ p (s a) = m.symm (s j)
      rw [s.symm_apply_eq, (m * p).symm_apply_eq, Equiv.Perm.mul_apply]
      exact (eq_comm : s j = m (p (s a)) ↔ m (p (s a)) = s j).trans
        m.eq_symm_apply.symm
  have same : (orbitRawEdgePull axis invert ∘ rawEdgeMul (recordedInverse turn)) =
      (fun e : Fin 40320 => (permIndex 8) (effect ((permIndex 8).symm e))) := by
    funext e
    simp only [Function.comp_apply, orbitRawEdgePull, rawEdgeMul, Equiv.symm_apply_apply, effect, m, s]
    rfl
  rw [same]
  exact RawColumnRoute.valid_of_imageAction (route := route) (planes := edgeImagePlanes8)
    (source := moveOrbitImageSource forward backward invert) (effect := effect)
    edgeImagePlanes8_sound expected stages checked

theorem RawColumnRoute.applyFast_eq_moveOrbit {route : RawColumnRoute}
    {axis : Fin 16} {turn : Fin 10} {invert : Bool}
    (valid : route.Valid (orbitRawEdgePull axis invert ∘ rawEdgeMul (recordedInverse turn)))
    (bits : Nat) :
    route.applyFast bits = (phaseRawMoveRoute turn).applyFast ((phaseFusedOrbitRoute axis invert).applyFast bits) := by
  let orbit := phaseFusedOrbitRoute axis invert
  let move := phaseRawMoveRoute turn
  have orbitValid := phaseFusedOrbitRoute_valid axis invert
  have moveValid := phaseRawMoveRoute_valid turn
  have composed := orbitValid.compose moveValid
  calc
    route.applyFast bits = route.apply bits := RawColumnRoute.applyFast_eq valid _
    _ = (orbit.compose move).apply bits := RawColumnRoute.apply_eq_of_valid valid composed _
    _ = (orbit.compose move).applyFast bits := (RawColumnRoute.applyFast_eq composed _).symm
    _ = move.applyFast (orbit.applyFast bits) := by
      simp only [RawColumnRoute.applyFast, RawColumnRoute.compose, applyLaneRoute, List.foldl_append]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
