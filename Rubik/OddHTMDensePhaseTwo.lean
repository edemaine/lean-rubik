module

public import Rubik.OddHTMPhaseTwo
public meta import Rubik.OddHTMPhaseTwo
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! Factorial indices for the independent components of the phase-two
bitmap. Each turn can be precomputed on the small component ranges. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def permIndex : (n : ℕ) → Equiv.Perm (Fin n) ≃ Fin n.factorial
  | 0 =>
    ⟨fun _ => ⟨0, by decide⟩, fun _ => 1, fun _ => Equiv.ext (fun i => i.elim0),
      fun i => Fin.ext (by
        have hi : i.val < 1 := i.isLt
        change 0 = i.val
        omega)⟩
  | n + 1 =>
    Equiv.Perm.decomposeFin.trans <|
      (Equiv.prodCongr (.refl _) (permIndex n)).trans <|
        finProdFinEquiv.trans (finCongr (Nat.factorial_succ n).symm)

theorem permIndex_decomposed (n : Nat) (a : Fin (n + 1)) (p : Equiv.Perm (Fin n)) :
    ((permIndex (n + 1)) (Equiv.Perm.decomposeFin.symm (a, p))).val =
      ((permIndex n) p).val + n.factorial * a.val := by
  simp only [permIndex, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply]
  rfl

def pairEmbedding (a : Fin 4) (b : Fin 3) : Fin 2 ↪ Fin 4 :=
  ⟨![a, a.succAbove b], by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (Fin.succAbove_ne a b h.symm)
    · exact False.elim (Fin.succAbove_ne a b h)
    · rfl⟩

theorem embedding_pair_ne (p : Fin 2 ↪ Fin 4) : p 1 ≠ p 0 := by
  intro h
  exact (by decide : (1 : Fin 2) ≠ 0) (p.injective h)

def middleIndex : (Fin 2 ↪ Fin 4) ≃ Fin 12 :=
  Equiv.trans
    { toFun := fun p => (p 0, (finSuccAboveEquiv (p 0)).symm ⟨p 1, embedding_pair_ne p⟩)
      invFun := fun (a, b) => pairEmbedding a b
      left_inv := by
        intro p
        apply Function.Embedding.ext
        intro i
        fin_cases i
        · rfl
        · exact congrArg Subtype.val ((finSuccAboveEquiv (p 0)).apply_symm_apply ⟨p 1, embedding_pair_ne p⟩)
      right_inv := by
        rintro ⟨a, b⟩
        refine Prod.ext rfl ?_
        exact (finSuccAboveEquiv a).symm_apply_apply b }
    finProdFinEquiv

set_option maxRecDepth 8192 in
theorem phaseMarkNodup :
    (markedStickers 3 .y).Nodup ∧ (markedStickers 2 .y).Nodup ∧ (markedStickers 2 .x).Nodup := by
  decide +kernel

def phaseCornerIndex : Mark 3 .y ≃ Fin 8 :=
  (phaseMarkNodup.1.getEquiv _).symm.trans (finCongr marked_sizes.1)

def phaseEdgeIndex : Mark 2 .y ≃ Fin 8 :=
  (phaseMarkNodup.2.1.getEquiv _).symm.trans (finCongr marked_sizes.2.1)

def phaseMiddleIndex : Mark 2 .x ≃ Fin 4 :=
  (phaseMarkNodup.2.2.getEquiv _).symm.trans (finCongr marked_sizes.2.2)

abbrev DensePhaseTwo := Fin 40320 × Fin 40320 × Fin 12

def densePhaseTwo : PhaseCoordinates ≃ DensePhaseTwo :=
  Equiv.prodCongr
    (phaseCornerIndex.permCongr.trans (permIndex 8))
    (Equiv.prodCongr
      (phaseEdgeIndex.permCongr.trans (permIndex 8))
      ((Equiv.embeddingCongr (.refl _) phaseMiddleIndex).trans middleIndex))

def densePhaseIndex : DensePhaseTwo ≃ Fin 19508428800 :=
  (Equiv.prodCongr (.refl _) finProdFinEquiv).trans finProdFinEquiv

def denseRank (p : preservedPhase) : Fin 19508428800 :=
  densePhaseIndex (densePhaseTwo (phaseCoordinates p))

theorem denseRank_bijective : Function.Bijective denseRank :=
  densePhaseIndex.bijective.comp (densePhaseTwo.bijective.comp phaseCoordinates_bijective)

end Rubik.Cube.Odd.HTM
