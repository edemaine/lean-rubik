module

public import Rubik.OddCenterBatch
public import Rubik.OddWholeCube
import Mathlib.Tactic

/-! The emitted strip plan consists of disjoint center rectangles,
so its odd lift preserves the exceptional stickers. -/

@[expose] public section

namespace Rubik.Cube.Odd

open Cube

theorem liftedPlan_preserves {m w : Nat} (q : State m) (p : Cube.Sticker (m + 1))
    (hp : ExceptionalPadded p) :
    execute ((Cube.permnet61SortedPlan w (restrict q)).map includeMove) q (collapseSticker p) =
      q (collapseSticker p) := by
  let P (word : List (Cube.Move m)) : Prop :=
    ∀ s : State m, execute (word.map includeMove) s (collapseSticker p) = s (collapseSticker p)
  have append (a b : List (Cube.Move m)) (ha : P a) (hb : P b) : P (a ++ b) := by
    intro s
    have hcat : execute ((a ++ b).map includeMove) s =
        execute (b.map includeMove) (execute (a.map includeMove) s) := by
      unfold execute
      rw [List.map_append, eval_append]
      rfl
    rw [hcat, hb, ha]
  have concat {A : Type} (l : List A) (word : A → List (Cube.Move m))
      (h : ∀ a ∈ l, P (word a)) : P (l.flatMap word) := by
    induction l with
    | nil => intro s; rfl
    | cons x tail ih =>
      exact append _ _ (h x List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
  let net := certified61
  have stage (t : {t : StageTemplate // t ∈ net.templates}) (hit : Fin m → Fin m → Bool)
      (hdiag : ∀ i, hit i i = false) :
      P (SortedCenterPlan.stageWord (net.realize m t) hit w) := by
    unfold SortedCenterPlan.stageWord
    apply concat
    intro k _
    unfold SortedCenterPlan.strip
    let rows := SortedCenterPlan.rows m w k
    let bit (a : Fin (SortedCenterPlan.height m w k)) := hit (rows a)
    have hd (a : Fin (SortedCenterPlan.height m w k)) : bit a (rows a) = false := hdiag _
    let sorted := SortedCenterPlan.sortedRecords bit
    have sortedPerm : sorted.Perm (Rubik.stripRecords bit) :=
      (SortedCenterPlan.sortedRecords_spec bit).1
    change P (StripEmission.emit (net.realize m t) rows sorted)
    rw [StripEmission.emit_eq_batch_of_no_diagonal net t rows bit hd sorted sortedPerm]
    apply concat
    intro run hr
    exact liftedBatch_preserves net t _ _
      (StripEmission.run_disjoint rows bit hd sortedPerm hr) p hp
  have loop (stages : List {t : StageTemplate // t ∈ net.templates})
      (mask : Nat → Fin m → Fin m → Bool) (diag : ∀ t i, mask t i i = false) :
      P (SortedCenterPlan.plan w (stages.map (net.realize m)) mask) := by
    induction stages generalizing mask with
    | nil => intro s; rfl
    | cons t tail ih =>
      simp only [List.map_cons, SortedCenterPlan.plan]
      exact append _ _ (stage t (mask 0) (diag 0)) (ih _ fun k => diag (k + 1))
  unfold Cube.permnet61SortedPlan
  rw [Cube.cached61Mask_eq]
  exact loop net.templates.attach _ (fun k i => by simp [Cube.permnet61Mask]) q

private theorem collapse_off_middle {m : Nat} (p : Cube.Sticker (m + 1))
    (away : ∀ a, (Cube.coordinate a p.val.1).1 ≠ Fin.last (m + 1)) :
    ∃ s : Cube.Sticker m, collapseSticker p = includeSticker s := by
  let f (d : Fin (m + 2)) : Fin (m + 1) := Fin.ofNat _ d.val
  have fzero : f 0 = 0 := by simp [f]
  refine ⟨Cube.mapSticker f fzero p, Subtype.ext ?_⟩
  have coord (c : Cube.Coord (m + 1)) (h : c.1 ≠ Fin.last (m + 1)) :
      collapseCoord c = some (Cube.mapCoord f c) := by
    obtain ⟨d, b⟩ := c
    obtain ⟨d, rfl⟩ := Fin.eq_castSucc_of_ne_last h
    simp [f, Cube.mapCoord, Fin.ofNat_eq_cast]
  rcases p with ⟨⟨⟨x, y, z⟩, face⟩, onSurface⟩
  change ((collapseCoord x, collapseCoord y, collapseCoord z), face) =
    ((some (Cube.mapCoord f x), some (Cube.mapCoord f y), some (Cube.mapCoord f z)), face)
  rw [coord x (away .x), coord y (away .y), coord z (away .z)]

theorem liftedPlan_solves_prepared {m w : Nat} (hm : 0 < m) (q : State m)
    (ready : ∀ d : Fin (m + 1), ∀ s : Sticker m, d ≠ 0 → LocalSticker d s → q s = solved s)
    (offMiddle : restrict (execute ((Cube.permnet61SortedPlan w (restrict q)).map includeMove) q) =
      Cube.solved) :
    execute ((Cube.permnet61SortedPlan w (restrict q)).map includeMove) q = solved := by
  funext s
  obtain ⟨p, rfl⟩ := collapseSticker_surjective m s
  rcases sticker_covered (by omega : 0 < m + 1) p with ⟨i, hi⟩ | ⟨i, j, k, hne, rfl⟩
  · rw [liftedPlan_preserves q p (.inl ⟨i, hi⟩)]
    obtain ⟨d, hd, hl⟩ := collapse_local_at hm i p (fun a => (hi a).imp_right Or.inl)
    exact ready d _ hd hl
  · by_cases hlast : i = Fin.last m ∨ j = Fin.last m
    · rw [liftedPlan_preserves q _ (.inr ⟨i, j, k, hne, hlast, rfl⟩)]
      have depths := speffz_depths i.succ j.succ k
      rcases hlast with rfl | rfl
      · obtain ⟨d, hd, hl⟩ := collapse_local_at hm j _ (fun a => by
          rcases depths a with h | h | h
          · exact .inl h
          · exact .inr (.inr h)
          · exact .inr (.inl h))
        exact ready d _ hd hl
      · obtain ⟨d, hd, hl⟩ := collapse_local_at hm i _ depths
        exact ready d _ hd hl
    · have away (a : Axis) :
          (Cube.coordinate a (speffz i.succ j.succ k).val.1).1 ≠ Fin.last (m + 1) := by
        intro h
        rcases speffz_depths i.succ j.succ k a with h0 | hi | hj
        · have e := congrArg Fin.val (h0.symm.trans h)
          simp at e
        · exact hlast (.inl (Fin.succ_injective _ (hi.symm.trans h)))
        · exact hlast (.inr (Fin.succ_injective _ (hj.symm.trans h)))
      obtain ⟨t, ht⟩ := collapse_off_middle _ away
      rw [ht]
      exact congrFun offMiddle t

end Rubik.Cube.Odd
