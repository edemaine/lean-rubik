module

public import Rubik.OddHTMRowBitmap
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Cache a left translation on the component permutations. This lets
the exception checker reuse the same move on many coordinates. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

def permutationRankStep (move : Equiv.Perm (Fin 8)) (i : Fin 40320) : Fin 40320 :=
  let codec := permIndex 8
  codec (move * codec.symm i)

theorem permutationRankStep_eq {A : Type} (e : A ≃ Fin 8) (a : Equiv.Perm A) (i : Fin 40320) :
    permutationRankStep (cachePerm (e.permCongr a)) i =
      (e.permCongr.trans (permIndex 8)) (a * ((e.permCongr.trans (permIndex 8)).symm i)) := by
  simp only [permutationRankStep, cachePerm_eq]
  change _ = (permIndex 8) (e.permCongr (a * (e.permCongr).symm ((permIndex 8).symm i)))
  rw [Equiv.permCongr_mul, Equiv.apply_symm_apply]

structure MemoPermutationStep where
  entries : Std.HashMap (Fin 40320) (Fin 40320)
  fallback : Fin 40320 → Fin 40320

def MemoPermutationStep.build (keys : List (Fin 40320)) (f : Fin 40320 → Fin 40320) :
    MemoPermutationStep :=
  ⟨keys.foldl (fun m k => m.insert k (f k)) {}, f⟩

def MemoPermutationStep.apply (step : MemoPermutationStep) (i : Fin 40320) : Fin 40320 :=
  match step.entries[i]? with
  | some j => j
  | none => step.fallback i

theorem MemoPermutationStep.build_apply (keys : List (Fin 40320)) (f : Fin 40320 → Fin 40320)
    (i : Fin 40320) : (build keys f).apply i = f i := by
  let valid (m : Std.HashMap (Fin 40320) (Fin 40320)) := ∀ k j, m[k]? = some j → j = f k
  have h : valid (keys.foldl (fun (m : Std.HashMap (Fin 40320) (Fin 40320)) k =>
      m.insert k (f k)) {}) := by
    apply List.foldlRecOn (motive := valid)
    · intro k j hj
      simp at hj
    · intro m hm a _ k j hj
      rw [Std.HashMap.getElem?_insert] at hj
      split at hj
      · rename_i hkey
        exact (Option.some.inj hj).symm.trans (congrArg f (beq_iff_eq.mp hkey))
      · exact hm k j hj
  simp only [apply, build]
  split
  · exact h _ _ (by assumption)
  · rfl

structure TranslationRanks where
  corners : List (Fin 40320)
  edges : List (Fin 40320)

def TranslationRanks.ofRows (q : List DensePhaseTwo) : TranslationRanks :=
  ⟨(Std.HashSet.ofList (q.map Prod.fst)).toList,
    (Std.HashSet.ofList (q.map (fun r => r.2.1))).toList⟩

structure CachedDenseTranslation where
  corners : MemoPermutationStep
  edges : MemoPermutationStep
  middle : Vector (Fin 12) 12

/-- Materialize the tables before passing a translation to an exception scan. -/
def cachedDenseStep (ranks : TranslationRanks) (a : preservedPhase) : CachedDenseTranslation :=
  let c := cachePerm (phaseCornerIndex.permCongr (markedPermutation a 3 .y))
  let e := cachePerm (phaseEdgeIndex.permCongr (markedPermutation a 2 .y))
  ⟨MemoPermutationStep.build ranks.corners (permutationRankStep c),
    MemoPermutationStep.build ranks.edges (permutationRankStep e),
    Vector.ofFn (denseMiddleStep a)⟩

def CachedDenseTranslation.apply (step : CachedDenseTranslation) (q : DensePhaseTwo) : DensePhaseTwo :=
  (step.corners.apply q.1, step.edges.apply q.2.1, step.middle[q.2.2.val])

theorem cachedDenseStep_eq (ranks : TranslationRanks) (a : preservedPhase) (q : DensePhaseTwo) :
    (cachedDenseStep ranks a).apply q = denseStep a q := by
  simp only [CachedDenseTranslation.apply, cachedDenseStep, MemoPermutationStep.build_apply,
    permutationRankStep_eq, Vector.getElem_ofFn, Fin.eta, denseStep, denseCornerStep, denseEdgeStep,
    cornerRankEquiv, edgeRankEquiv]
  rfl

end Rubik.Cube.Odd.HTM
