module

public import Rubik.OddHTMEdgeImagePlaneData
public import Rubik.OddHTMRoutedPhaseRawMoveModel
import Mathlib.Tactic

/-! Each subgroup move or symmetry acts on an image plane by changing its
position, label, or both. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

def leftImageSource (backward : Vector (Fin 8) 8) (j a : Fin 8) : Fin 8 × Fin 8 :=
  (j, backward[a.val])

def conjugateImageSource (forward : Vector (Fin 8) 8) (j a : Fin 8) : Fin 8 × Fin 8 :=
  (forward[j.val], forward[a.val])

theorem RawColumnRoute.valid_of_leftImages {route : RawColumnRoute} {a : preservedPhase}
    {backward : Vector (Fin 8) 8} (images : backward = Vector.ofFn (edges a).symm)
    (stages : route.checkStages = true)
    (checked : route.checkImageAction edgeImagePlanes8 (leftImageSource backward) = true) :
    route.Valid (rawEdgeMul a) := by
  apply RawColumnRoute.valid_of_imageAction (effect := fun p => edges a * p) edgeImagePlanes8_sound
    _ stages checked
  intro p j label
  simp only [Equiv.Perm.mul_apply, leftImageSource, images, Vector.getElem_ofFn, Fin.eta]
  constructor
  · intro h
    simpa only [Equiv.symm_apply_apply] using congrArg (edges a).symm h
  · intro h
    rw [h, Equiv.apply_symm_apply]

theorem RawColumnRoute.valid_of_conjugateImages {route : RawColumnRoute} {a : Fin 16}
    {forward : Vector (Fin 8) 8} (images : forward = Vector.ofFn (axialOuterEdgePerm a))
    (stages : route.checkStages = true)
    (checked : route.checkImageAction edgeImagePlanes8 (conjugateImageSource forward) = true) :
    route.Valid (orbitRawEdgePull a false) := by
  let s := axialOuterEdgePerm a
  apply RawColumnRoute.valid_of_imageAction (effect := fun p => s⁻¹ * p * s) edgeImagePlanes8_sound
    _ stages checked
  intro p j label
  simp only [Equiv.Perm.mul_apply, conjugateImageSource, images, Vector.getElem_ofFn, Fin.eta]
  change s.symm (p (s j)) = label ↔ p (s j) = s label
  exact s.symm_apply_eq

theorem RawColumnRoute.valid_of_inverseImages {route : RawColumnRoute}
    (stages : route.checkStages = true)
    (checked : route.checkImageAction edgeImagePlanes8 (fun j a => (a,j)) = true) :
    route.Valid (fun e => (permIndex 8) ((permIndex 8).symm e)⁻¹) := by
  apply RawColumnRoute.valid_of_imageAction (effect := Inv.inv) edgeImagePlanes8_sound
    _ stages checked
  intro p j a
  change p.symm j = a ↔ p a = j
  constructor
  · intro h
    rw [← h, Equiv.apply_symm_apply]
  · intro h
    rw [← h, Equiv.symm_apply_apply]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
