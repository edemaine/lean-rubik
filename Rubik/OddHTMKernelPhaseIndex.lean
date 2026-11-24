module

public import Rubik.OddHTMKernelPhaseExact
public import Rubik.OddHTMDensePhaseTwo
import Mathlib.Algebra.Group.Units.Equiv

/-! Independent phase-two coordinates with kernel-checked sticker indexing. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

def phaseMarkIndex (arity : Nat) (label : Axis) (n : Nat)
    (h : (markedStickers arity label).length = n) : Mark arity label ≃ Fin n :=
  ((referenceStickers_nodup.filter _).getEquiv (markedStickers arity label)).symm.trans
    (finCongr h)

def cornerIndex : Equiv.Perm (Mark 3 .y) ≃ Fin 40320 :=
  (phaseMarkIndex 3 .y 8 marked_sizes.1).permCongr.trans (permIndex 8)

def edgeIndex : Equiv.Perm (Mark 2 .y) ≃ Fin 40320 :=
  (phaseMarkIndex 2 .y 8 marked_sizes.2.1).permCongr.trans (permIndex 8)

def sliceIndex : (Fin 2 ↪ Mark 2 .x) ≃ Fin 12 :=
  (Equiv.embeddingCongr (.refl _) (phaseMarkIndex 2 .x 4 marked_sizes.2.2)).trans middleIndex

def denseCoordinates (p : preservedPhase) : DensePhaseTwo :=
  (cornerIndex (phaseCoordinates p).1, edgeIndex (phaseCoordinates p).2.1,
    sliceIndex (phaseCoordinates p).2.2)

theorem denseCoordinates_bijective : Function.Bijective denseCoordinates :=
  (Equiv.prodCongr cornerIndex (Equiv.prodCongr edgeIndex sliceIndex)).bijective.comp
    phaseCoordinates_bijective

def cornerStep (a : preservedPhase) : Equiv.Perm (Fin 40320) :=
  cornerIndex.symm.trans ((Equiv.mulLeft (markedPerm a 3 .y)).trans cornerIndex)

def edgeStep (a : preservedPhase) : Equiv.Perm (Fin 40320) :=
  edgeIndex.symm.trans ((Equiv.mulLeft (markedPerm a 2 .y)).trans edgeIndex)

def sliceStep (a : preservedPhase) : Equiv.Perm (Fin 12) :=
  sliceIndex.symm.trans ((Equiv.embeddingCongr (.refl _) (markedPerm a 2 .x)).trans sliceIndex)

def denseStep (a : preservedPhase) : Equiv.Perm DensePhaseTwo :=
  Equiv.prodCongr (cornerStep a) (Equiv.prodCongr (edgeStep a) (sliceStep a))

private theorem phaseCoordinates_mul (a b : preservedPhase) :
    phaseCoordinates (a * b) =
      (markedPerm a 3 .y * (phaseCoordinates b).1,
        markedPerm a 2 .y * (phaseCoordinates b).2.1,
        Equiv.embeddingCongr (.refl _) (markedPerm a 2 .x) (phaseCoordinates b).2.2) := rfl

theorem denseStep_correct (a b : preservedPhase) :
    denseStep a (denseCoordinates b) = denseCoordinates (a * b) := by
  simp only [denseCoordinates, denseStep, Equiv.prodCongr_apply, Prod.map, cornerStep, edgeStep,
    sliceStep, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_mulLeft, phaseCoordinates_mul]

end Rubik.Cube.Odd.HTM.WordCertificate
