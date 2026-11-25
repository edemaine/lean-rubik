module

public import Rubik.OddPadding
public import Rubik.SortedCenterPlan
import Mathlib.Tactic

/-! The even center batches use only the ordinary slice depths of an
odd cube and fix every exceptional sticker. -/

@[expose] public section

namespace Rubik.Cube.Odd

open Cube

/-- The ordinary depths embed in the padded even cube in their original order. -/
theorem castSucc_depthList {m : Nat} (s : Finset (Fin m)) :
    (depthList s).map Fin.castSucc = depthList (s.map Fin.castSuccEmb) := by
  have mono : StrictMonoOn (Fin.castSuccEmb : Fin m → Fin (m + 1)) s :=
    fun _ _ _ _ h => h
  rw [depthList, depthList, ← mono.map_finsetSort, List.map_map, List.map_map]
  rfl

theorem castSucc_batchWord {m : Nat} (rows cols : List (Fin (m + 1)))
    (word : List (Cube.Move 2)) :
    (batchWord rows cols word).map (Cube.mapMove Fin.castSucc) =
      batchWord (rows.map Fin.castSucc) (cols.map Fin.castSucc) word := by
  simp only [batchWord, List.map_flatMap]
  apply List.flatMap_congr
  rintro ⟨a, ⟨d, b⟩, θ⟩ _
  fin_cases d <;>
    simp only [expandReferenceTurn, depthsFor, layerWord, List.map_map, List.map_cons,
      List.map_nil, Function.comp_def, Cube.mapMove, Cube.mapCoord, Fin.castSucc_zero]

theorem expand_include {m : Nat} (word : List (Cube.Move m)) :
    (word.map includeMove).flatMap expandMove = word.map (Cube.mapMove Fin.castSucc) := by
  induction word with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨a, ⟨d, b⟩, θ⟩
    simp only [List.map_cons, List.flatMap_cons, ih]
    rfl

def ExceptionalPadded {m : Nat} (p : Cube.Sticker (m + 1)) : Prop :=
  (∃ i : Fin (m + 1), OneDepth i.succ p) ∨
    ∃ (i j : Fin (m + 1)) (k : Fin 24), i ≠ j ∧
      (i = Fin.last m ∨ j = Fin.last m) ∧ speffz i.succ j.succ k = p

theorem liftedBatch_preserves {m : Nat} (net : CertifiedSchedule)
    (t : {t : StageTemplate // t ∈ net.templates}) (rows cols : Finset (Fin m))
    (disjoint : Disjoint rows cols) (p : Cube.Sticker (m + 1)) (hp : ExceptionalPadded p)
    (q : State m) :
    execute ((batchWord (depthList rows) (depthList cols) t.val.word).map includeMove)
      q (collapseSticker p) = q (collapseSticker p) := by
  let r := rows.map Fin.castSuccEmb
  let c := cols.map Fin.castSuccEmb
  have disjoint' : Disjoint r c := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hb
    have equal : y = x := Fin.castSuccEmb.injective he
    exact Finset.disjoint_left.mp disjoint hx (equal ▸ hy)
  have batch :
      (batchWord (depthList rows) (depthList cols) t.val.word).map (Cube.mapMove Fin.castSucc) =
        correctedBatch r c t.val.word := by
    rw [castSucc_batchWord, castSucc_depthList, castSucc_depthList]
    simp [correctedBatch, r, c, Finset.disjoint_iff_inter_eq_empty.mp disjoint']
  have prepared := execute_expandWord
    ((batchWord (depthList rows) (depthList cols) t.val.word).map includeMove) q
  rw [expand_include, batch] at prepared
  have eq := congrFun prepared p
  change Cube.execute (correctedBatch r c t.val.word) (q ∘ collapseSticker) p =
    execute ((batchWord (depthList rows) (depthList cols) t.val.word).map includeMove)
      q (collapseSticker p) at eq
  rw [← eq]
  rcases hp with ⟨i, hi⟩ | ⟨i, j, k, hne, hlast, rfl⟩
  · obtain ⟨s, rfl⟩ := Cube.liftOne_surjective_on i.succ p hi
    have he := Cube.liftOne_projectWord (Fin.succ_ne_zero i) (correctedBatch r c t.val.word) s
    rw [eval_projectCorrectedBatch _ _ _ _ (List.all_eq_true.mp net.quiet _ t.property),
      Equiv.Perm.one_apply] at he
    exact congrArg (q ∘ collapseSticker) ((Equiv.symm_apply_eq _).mpr he)
  · have noLast (xs : Finset (Fin m)) : Fin.last m ∉ xs.map Fin.castSuccEmb := by
      intro h
      obtain ⟨x, _, he⟩ := Finset.mem_map.mp h
      exact Fin.castSucc_ne_last x he
    have outside : ¬ (i ∈ r ∧ j ∈ c) := by
      rintro ⟨hi, hj⟩
      rcases hlast with rfl | rfl
      · exact noLast rows hi
      · exact noLast cols hj
    have he := (net.realize (m + 1) t).effect r c (q ∘ collapseSticker) i j
    rw [ite_eq_right outside] at he
    simp only [centerGrid, hne, ite_false, Option.some.injEq] at he
    exact faceIndex_injective (congrFun he k)

end Rubik.Cube.Odd
