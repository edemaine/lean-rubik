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

def cachedPermutationStep {A : Type} (e : A ≃ Fin 8) (a : Equiv.Perm A) :
    Fin 40320 → Fin 40320 :=
  let move := cachePerm (e.permCongr a)
  let codec := permIndex 8
  fun i => codec (move * codec.symm i)

theorem cachedPermutationStep_eq {A : Type} (e : A ≃ Fin 8) (a : Equiv.Perm A) (i : Fin 40320) :
    cachedPermutationStep e a i =
      (e.permCongr.trans (permIndex 8)) (a * ((e.permCongr.trans (permIndex 8)).symm i)) := by
  simp only [cachedPermutationStep, cachePerm_eq]
  change _ = (permIndex 8) (e.permCongr (a * (e.permCongr).symm ((permIndex 8).symm i)))
  rw [Equiv.permCongr_mul, Equiv.apply_symm_apply]

def memoPermutationStep (keys : List (Fin 40320)) (f : Fin 40320 → Fin 40320) :
    Fin 40320 → Fin 40320 :=
  let cache := keys.foldl (fun (m : Std.HashMap (Fin 40320) (Fin 40320)) k => m.insert k (f k)) {}
  fun i => match cache[i]? with
    | some j => j
    | none => f i

theorem memoPermutationStep_eq (keys : List (Fin 40320)) (f : Fin 40320 → Fin 40320)
    (i : Fin 40320) : memoPermutationStep keys f i = f i := by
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
  unfold memoPermutationStep
  split
  · exact h _ _ (by assumption)
  · rfl

structure TranslationRanks where
  corners : List (Fin 40320)
  edges : List (Fin 40320)

def TranslationRanks.ofRows (q : List DensePhaseTwo) : TranslationRanks :=
  ⟨(Std.HashSet.ofList (q.map Prod.fst)).toList,
    (Std.HashSet.ofList (q.map (fun r => r.2.1))).toList⟩

def cachedDenseStep (ranks : TranslationRanks) (a : preservedPhase) : DensePhaseTwo → DensePhaseTwo :=
  let corners := memoPermutationStep ranks.corners
    (cachedPermutationStep phaseCornerIndex (markedPermutation a 3 .y))
  let edges := memoPermutationStep ranks.edges
    (cachedPermutationStep phaseEdgeIndex (markedPermutation a 2 .y))
  let middle := Vector.ofFn (denseMiddleStep a)
  fun q => (corners q.1, edges q.2.1, middle[q.2.2.val])

theorem cachedDenseStep_eq (ranks : TranslationRanks) (a : preservedPhase) (q : DensePhaseTwo) :
    cachedDenseStep ranks a q = denseStep a q := by
  simp only [cachedDenseStep, memoPermutationStep_eq, cachedPermutationStep_eq, Vector.getElem_ofFn,
    Fin.eta, denseStep, denseCornerStep, denseEdgeStep, cornerRankEquiv, edgeRankEquiv]
  rfl

end Rubik.Cube.Odd.HTM
