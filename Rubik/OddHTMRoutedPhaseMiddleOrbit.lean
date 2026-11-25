module

public import Rubik.OddHTMRoutedPhaseOrbitRows
public import Rubik.OddHTMKernelPhaseExact
import Mathlib.Tactic

/-! Axial symmetry permutes the middle-edge cubies, including when it changes
which sticker is used as a marker. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def indexedAxialMiddleImages : Vector (Vector (Fin 4) 4 × Vector (Fin 4) 4) 16 := #v[
  (#v[0, 1, 2, 3], #v[0, 1, 2, 3]),
  (#v[1, 0, 3, 2], #v[1, 0, 3, 2]),
  (#v[1, 3, 0, 2], #v[2, 0, 3, 1]),
  (#v[3, 2, 1, 0], #v[3, 2, 1, 0]),
  (#v[2, 0, 3, 1], #v[1, 3, 0, 2]),
  (#v[2, 3, 0, 1], #v[2, 3, 0, 1]),
  (#v[3, 1, 2, 0], #v[3, 1, 2, 0]),
  (#v[0, 2, 1, 3], #v[0, 2, 1, 3]),
  (#v[2, 3, 0, 1], #v[2, 3, 0, 1]),
  (#v[3, 2, 1, 0], #v[3, 2, 1, 0]),
  (#v[0, 2, 1, 3], #v[0, 2, 1, 3]),
  (#v[1, 0, 3, 2], #v[1, 0, 3, 2]),
  (#v[3, 1, 2, 0], #v[3, 1, 2, 0]),
  (#v[0, 1, 2, 3], #v[0, 1, 2, 3]),
  (#v[2, 0, 3, 1], #v[1, 3, 0, 2]),
  (#v[1, 3, 0, 2], #v[2, 0, 3, 1])
]

def axialMiddleTo (a : Fin 16) (i : Fin 4) : Fin 4 :=
  indexedAxialMiddleImages[a.val].1[i.val]

def axialMiddleFrom (a : Fin 16) (i : Fin 4) : Fin 4 :=
  indexedAxialMiddleImages[a.val].2[i.val]

theorem axialMiddleTo_from (a : Fin 16) (i : Fin 4) : axialMiddleTo a (axialMiddleFrom a i) = i := by
  fin_cases a <;> fin_cases i <;> decide +kernel

theorem axialMiddleFrom_to (a : Fin 16) (i : Fin 4) : axialMiddleFrom a (axialMiddleTo a i) = i := by
  fin_cases a <;> fin_cases i <;> decide +kernel

def indexedAxialMiddlePerm (a : Fin 16) : Equiv.Perm (Fin 4) :=
  ⟨axialMiddleTo a, axialMiddleFrom a, axialMiddleFrom_to a, axialMiddleTo_from a⟩

def middleRankSticker (i : Fin 4) : Sticker 0 := (phaseMiddleIndex.symm i).val

private theorem middleRankSticker_moves (g : preservedPhase) (i : Fin 4) :
    middleRankSticker (middle g i) = g.val (middleRankSticker i) := by
  simp only [middleRankSticker, markedAction, MonoidHom.coe_mk, OneHom.coe_mk,
    Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

def middleRankCubie (i : Fin 4) : EdgeIndex := (edgeCode (middleRankSticker i)).1

private theorem middleRankCubie_injective : Function.Injective middleRankCubie := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem middleRankSticker_isEdge (i : Fin 4) :
    edgeSticker (edgeCode (middleRankSticker i)) = middleRankSticker i := by
  fin_cases i <;> decide +kernel

private theorem axialMiddleRankSticker_isEdge (a : Fin 16) (i : Fin 4) :
    edgeSticker (edgeCode (axialAt a (middleRankSticker i))) = axialAt a (middleRankSticker i) := by
  fin_cases a <;> fin_cases i <;> decide +kernel

private theorem axialMiddleRankCubie (a : Fin 16) (i : Fin 4) :
    (edgeCode (axialAt a (middleRankSticker i))).1 = middleRankCubie (axialMiddleTo a i) := by
  fin_cases a <;> fin_cases i <;> decide +kernel

private theorem edgeCubie_moves {g : PositionPerm} (reachable : g ∈ cubeGroup) {x y : Sticker 0}
    (edgeX : edgeSticker (edgeCode x) = x) (edgeY : edgeSticker (edgeCode y) = y)
    (same : (edgeCode x).1 = (edgeCode y).1) :
    (edgeCode (g x)).1 = (edgeCode (g y)).1 := by
  obtain ⟨model⟩ := cubeGroup_cubies reachable
  have code (u : EdgeSticker) : edgeCode (edgeSticker u) = u := by
    rcases u with ⟨p,q⟩
    fin_cases p <;> fin_cases q <;> decide +kernel
  have hx := congrArg (fun s => (edgeCode s).1) (model.edge_agrees (edgeCode x))
  have hy := congrArg (fun s => (edgeCode s).1) (model.edge_agrees (edgeCode y))
  simp only [code, EdgeAction.onSticker, edgeX, edgeY] at hx hy
  rw [← hx, ← hy, same]

private theorem axialConjugate_middle (a : Fin 16) (g : preservedPhase) :
    middle (axialConjugate (axialSlot a) g) =
      (indexedAxialMiddlePerm a)⁻¹ * middle g * indexedAxialMiddlePerm a := by
  apply Equiv.ext
  intro i
  let s := indexedAxialMiddlePerm a
  let h := axialConjugate (axialSlot a) g
  apply s.injective
  change axialMiddleTo a (middle h i) = s (s.symm (middle g (s i)))
  rw [Equiv.apply_symm_apply]
  apply middleRankCubie_injective
  rw [← axialMiddleRankCubie, middleRankSticker_moves]
  have image : axialAt a (h.val (middleRankSticker i)) = g.val (axialAt a (middleRankSticker i)) := by
    change axialAt a ((axialAt a).symm (g.val (axialAt a (middleRankSticker i)))) =
      g.val (axialAt a (middleRankSticker i))
    exact (axialAt a).apply_symm_apply _
  rw [image]
  change (edgeCode (g.val (axialAt a (middleRankSticker i)))).1 =
    (edgeCode (middleRankSticker (middle g (axialMiddleTo a i)))).1
  rw [middleRankSticker_moves]
  exact edgeCubie_moves g.property.1 (axialMiddleRankSticker_isEdge a i)
    (middleRankSticker_isEdge (axialMiddleTo a i)) (axialMiddleRankCubie a i)

def orbitMiddlePull (a : Fin 16) (invert : Bool) (m : Fin 24) : Fin 24 :=
  let p := (permIndex 4).symm m
  let s := indexedAxialMiddlePerm a
  (permIndex 4) (s⁻¹ * (if invert then p⁻¹ else p) * s)

theorem phaseRowOrbit_middle (a : Fin 16) (invert : Bool) (g : preservedPhase) :
    (PairedPhaseTwo.coords (phaseRowOrbit a invert g)).2.2 =
      orbitMiddlePull a invert (PairedPhaseTwo.coords g).2.2 := by
  change (permIndex 4) (middle (axialConjugate (axialSlot a) (if invert then g⁻¹ else g))) =
    (permIndex 4) ((indexedAxialMiddlePerm a)⁻¹ *
      (if invert then ((permIndex 4).symm ((permIndex 4) (middle g)))⁻¹
       else (permIndex 4).symm ((permIndex 4) (middle g))) * indexedAxialMiddlePerm a)
  rw [axialConjugate_middle, Equiv.symm_apply_apply]
  cases invert <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_inv]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
