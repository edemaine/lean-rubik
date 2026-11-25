module

public import Rubik.OddHTMRoutedPhaseImageCheckedRoutes
public import Rubik.OddHTMRoutedPhaseRawReplay
import Mathlib.Tactic

/-! Compose the three generator routes to transport an outer-edge column
to any axial representative, with an optional inversion. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover

set_option maxRecDepth 8192

private theorem rawEdgeRank_surjective : Function.Surjective rawEdgeRank := by
  intro e
  have reaches : Function.Surjective CosetBitmap.rowCoords :=
    densePhaseTwo.surjective.comp phaseCoordinates_bijective.2
  obtain ⟨g, coords⟩ := reaches (0, e, 0)
  exact ⟨g, congrArg (fun x : DensePhaseTwo => x.2.1) coords⟩

def rawAxisEdgeWord : List (Fin 3) → Fin 40320 → Fin 40320
  | [] => id
  | t :: rest => rawAxisEdgeWord rest ∘ orbitRawEdgePull (generatorIndex t) false

def rawAxisRouteWord : List (Fin 3) → RawColumnRoute
  | [] => ⟨[]⟩
  | t :: rest => (rawAxisRouteWord rest).compose rawAxialGenerators[t.val].route

private theorem rawAxisRouteWord_valid (word : List (Fin 3)) :
    (rawAxisRouteWord word).Valid (rawAxisEdgeWord word) := by
  induction word with
  | nil => exact ⟨fun _ m => (List.not_mem_nil m).elim, fun _ m => (List.not_mem_nil m).elim,
      fun _ => rfl⟩
  | cons head tail ih =>
    exact ih.compose (phaseRawAxialGenerator_valid head)

private theorem rawAxisEdgeWord_eq (word : List (Fin 3)) (g : preservedPhase) :
    rawAxisEdgeWord word (rawEdgeRank g) = rawEdgeRank (axialConjugate (word.map generator).prod g) := by
  induction word generalizing g with
  | nil =>
    change (permIndex 8) (PairedPhaseTwo.edges g) =
      (permIndex 8) (PairedPhaseTwo.edges (axialConjugate 1 g))
    have identity : axialConjugate 1 g = g := by
      apply Subtype.ext
      change (1 : PositionPerm)⁻¹ * g.val * 1 = g.val
      simp
    rw [identity]
  | cons t rest ih =>
    change rawAxisEdgeWord rest (orbitRawEdgePull (generatorIndex t) false (rawEdgeRank g)) =
      rawEdgeRank (axialConjugate (generator t * (rest.map generator).prod) g)
    rw [axialConjugate_mul]
    have move : orbitRawEdgePull (generatorIndex t) false (rawEdgeRank g) =
        rawEdgeRank (axialConjugate (generator t) g) := (phaseRowOrbit_edge (generatorIndex t) false g).symm
    rw [move, ih]

theorem rawAxisRoute_valid (a : Fin 16) :
    (rawAxisRouteWord (generatorWords[a.val])).Valid (orbitRawEdgePull a false) := by
  have perm : rawAxisEdgeWord (generatorWords[a.val]) = orbitRawEdgePull a false := by
    funext e
    obtain ⟨g, rfl⟩ := rawEdgeRank_surjective e
    rw [rawAxisEdgeWord_eq, generatorWord_product]
    exact phaseRowOrbit_edge a false g
  rw [← perm]
  exact rawAxisRouteWord_valid _

def phaseRawOrbitRoute (a : Fin 16) (invert : Bool) : RawColumnRoute :=
  let axial := rawAxisRouteWord (generatorWords[a.val])
  if invert then axial.compose phaseRawInverseRoute else axial

theorem phaseRawOrbitRoute_valid (a : Fin 16) (invert : Bool) :
    (phaseRawOrbitRoute a invert).Valid (orbitRawEdgePull a invert) := by
  cases invert
  · exact rawAxisRoute_valid a
  · have both := (rawAxisRoute_valid a).compose phaseRawInverseRoute_valid
    have acts : orbitRawEdgePull a false ∘ (fun e : Fin 40320 =>
        (permIndex 8) ((permIndex 8).symm e)⁻¹) = orbitRawEdgePull a true := by
      funext e
      let inv := ((permIndex 8).symm (e : Fin (Nat.factorial 8)))⁻¹
      change (permIndex 8) ((axialOuterEdgePerm a)⁻¹ * (permIndex 8).symm ((permIndex 8) inv) *
        axialOuterEdgePerm a) = (permIndex 8) ((axialOuterEdgePerm a)⁻¹ * inv * axialOuterEdgePerm a)
      exact congrArg (fun p : Equiv.Perm (Fin 8) =>
        (permIndex 8) ((axialOuterEdgePerm a)⁻¹ * p * axialOuterEdgePerm a))
        ((permIndex 8).symm_apply_apply inv)
    rw [acts] at both
    exact both

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
