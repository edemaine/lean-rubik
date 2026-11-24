module

public import Rubik.OddHTMCornerDiameterCheck
import Mathlib.Tactic

/-! Every mark in the fixed-corner search has a bounded word witness. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace CornerAnchor

open CosetBitmap

private theorem denseKey_fst (k : Key) : (denseKey k).1 = permIndex 7 k.1 := rfl

private theorem denseKey_snd (k : Key) : (denseKey k).2 = twistIndex k.2 := rfl

private theorem step_fst (t : Turn) (p : Equiv.Perm (Fin 7))
    (a b : Fin 6 → CornerTwist) : (step t (p, a)).1 = (step t (p, b)).1 := rfl

private theorem step_snd (t : Turn) (a b : Equiv.Perm (Fin 7))
    (q : Fin 6 → CornerTwist) : (step t (a, q)).2 = (step t (b, q)).2 := rfl

private theorem table_apply (t : Turn) (k : Key) :
    (table t).apply (rank k) = rank (step t k) := by
  rcases k with ⟨p, q⟩
  simp only [MoveTable.apply, rank, Equiv.trans_apply, Equiv.symm_apply_apply, table,
    Vector.getElem_ofFn, Fin.eta, denseKey_fst, denseKey_snd]
  apply congrArg finProdFinEquiv
  apply Prod.ext
  · let i : Fin 5040 := permIndex 7 p
    let f (j : Fin 5040) : Fin 5040 := permIndex 7 (step t ((permIndex 7).symm j, fun _ => 0)).1
    change (Vector.ofFn f)[i.val] = _
    rw [Vector.getElem_ofFn]
    change f i = _
    simp only [f, i, Equiv.symm_apply_apply, denseKey_fst]
    exact congrArg (permIndex 7) (step_fst t p _ q)
  · rw [denseKey_snd]
    exact congrArg twistIndex (step_snd t 1 p q)

private def Reached (radius : Nat) (i : Index) : Prop :=
  ∃ w : List Turn, w.length ≤ radius ∧ Anchored (wordCornerAction w) ∧
    rank (encode (wordCornerAction w)) = i

private def SearchState.sound (s : SearchState) (radius : Nat) : Prop :=
  (∀ i : Index, marked s.visited i.val = true → Reached radius i) ∧
    ∀ i ∈ s.frontier, Reached radius i

private theorem Reached.mono {a b : Nat} {i : Index} (h : Reached a i) (hle : a ≤ b) : Reached b i := by
  obtain ⟨w, hw, hfixed, he⟩ := h
  exact ⟨w, hw.trans hle, hfixed, he⟩

private theorem insertNew_sound {s : SearchState} {radius : Nat} {i : Index}
    (hs : s.sound radius) (hi : Reached radius i) : (insertNew s i).sound radius := by
  unfold insertNew
  split
  · exact hs
  · refine ⟨?_, ?_⟩
    · intro j hj
      change marked (CosetBitmap.insert s.visited i.val) j.val = true at hj
      rw [marked_insert, Bool.or_eq_true] at hj
      rcases hj with old | added
      · exact hs.1 j old
      · exact Fin.ext (of_decide_eq_true added).1 ▸ hi
    · intro j hj
      rcases Array.mem_push.mp hj with hj | rfl
      · exact hs.2 j hj
      · exact hi

private theorem nextFrontier_sound {s : SearchState} {radius : Nat} (h : s.sound radius) :
    (nextFrontier s).sound (radius + 1) := by
  rw [nextFrontier, ← Array.foldl_toList]
  refine List.foldlRecOn (motive := fun acc => SearchState.sound acc (radius + 1)) _ _ ?_ ?_
  · exact ⟨fun i hi => (h.1 i hi).mono (Nat.le_succ _), by simp⟩
  · intro acc ha i hi
    obtain ⟨w, hw, hfixed, rfl⟩ := h.2 i (by simpa using hi)
    refine List.foldlRecOn (motive := fun prior => SearchState.sound prior (radius + 1)) _ _ ha ?_
    rintro prior hs ⟨t, tab⟩ ht
    obtain ⟨u, hu, he⟩ := List.mem_map.mp ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    apply insertNew_sound hs
    refine ⟨u :: w, by simpa only [List.length_cons] using Nat.succ_le_succ hw,
      anchored_comp hfixed (mem_moves_anchored hu), ?_⟩
    rw [table_apply, step, decode_encode hfixed, wordCornerAction]

private theorem start_sound : start.sound 0 := by
  have h0 : Reached 0 startIndex := ⟨[], le_rfl, ⟨rfl, rfl⟩, rfl⟩
  constructor
  · intro i hi
    simp only [start, marked_insert, marked_empty, Bool.false_or] at hi
    exact Fin.ext (of_decide_eq_true hi).1 ▸ h0
  · intro i hi
    have he : i = startIndex := by simpa [start] using hi
    exact he.symm ▸ h0

private theorem search_sound (radius : Nat) : (search radius).sound radius := by
  induction radius with
  | zero => simpa only [search, Nat.fold_zero] using start_sound
  | succ r ih => simpa only [search, Nat.fold_succ] using nextFrontier_sound ih

theorem exists_word {a : CornerAction} (ha : Anchored a) :
    ∃ w : List Turn, w.length ≤ 11 ∧ wordCornerAction w = a := by
  let index := rank (encode a)
  have hm := List.all_eq_true.mp fixedCorner_checked index (List.mem_finRange index)
  obtain ⟨w, hw, hfixed, he⟩ := (search_sound 11).1 index hm
  exact ⟨w, hw, encode_injective hfixed ha (rank.injective he)⟩

end CornerAnchor

/-- Fourteen face turns suffice to solve the corners, with no constraint on the edges. -/
theorem corner_solve_fourteen (w : List Turn) :
    ∃ u : List Turn, u.length ≤ 14 ∧
      ∀ e : CornerSticker, eval action (w ++ u) (cornerSticker e) = cornerSticker e := by
  obtain ⟨s, hs, hfixed⟩ := CornerAnchor.exists_setup w
  obtain ⟨v, hv, haction⟩ := CornerAnchor.exists_word hfixed
  refine ⟨s ++ undo inverseTurn v, by rw [List.length_append, undo_length]; omega, ?_⟩
  intro e
  rw [← List.append_assoc, eval_append, Equiv.Perm.mul_apply,
    eval_undo action inverseTurn inverseTurn_action, ← wordCornerAction_apply,
    ← haction, wordCornerAction_apply]
  exact (eval action v).symm_apply_apply _

end Rubik.Cube.Odd.HTM
