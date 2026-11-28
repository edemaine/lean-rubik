module

public import Rubik.OddHTMCornerAnchorChecks
import Mathlib.Tactic

/-! Turn the checked corner bitmaps into bounded words fixing the anchor. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor

open Network Checks

/-- Read a twist bit from its packed permutation block. -/
theorem rowAt_testBit (layer : RowLayer) (b : Fin 70) (j : Fin 72)
    {q : Nat} (hq : q < 1024) :
    (rowAt layer (rowEquiv (b, j))).testBit q =
      layer[b.val].testBit (1024 * j.val + q) := by
  have hb : (rowEquiv (b, j)).val / 72 = b.val := by
    change (j.val + 72 * b.val) / 72 = b.val
    have := j.isLt
    omega
  have hj : (rowEquiv (b, j)).val % 72 = j.val := by
    change (j.val + 72 * b.val) % 72 = j.val
    have := j.isLt
    omega
  simp only [rowAt, Nat.testBit_mod_two_pow, hq, decide_true, Bool.true_and, hb, hj,
    Nat.testBit_shiftRight]

/-- Read one bit from the corresponding lane of a packed block. -/
theorem packet_testBit (f : Fin 72 → Nat) (j : Fin 72) {q : Nat} (hq : q < 1024) :
    (packet f).testBit (1024 * j.val + q) = (f j).testBit q := by
  rw [packet, packRows_testBit _ _ _ _ hq, List.getElem?_map]
  have he : (List.finRange 72)[j.val]? = some j := by
    rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
    congr
  simp only [he, Option.map_some, Option.getD_some]

/-- A bit set in a union is set in the initial mask or in one of the inserted masks. -/
theorem foldl_or_testBit {α : Type*} (xs : List α) (f : α → Nat) (acc k : Nat) :
    ((xs.foldl (fun x t => x ||| f t) acc).testBit k = true) ↔
      acc.testBit k = true ∨ (∃ x ∈ xs, (f x).testBit k = true) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    aesop

private theorem pullRow_correct (t : Fin 9) (b : Fin 70) (j : Fin 72)
    (q : Fin 729) (hp : predecessorCheck t b = true) (hr : routeCheck t = true)
    (layer : RowLayer) (h : (pulledRows layer b t).testBit (1024 * j.val + q.val) = true) :
    let k := step (anchorTurn (inverseAnchor t)) (denseKey.symm (rowEquiv (b, j), q))
    (rowAt layer (denseKey k).1).testBit (denseKey k).2.val = true := by
  let target := denseKey.symm (rowEquiv (b, j), q)
  let k := step (anchorTurn (inverseAnchor t)) target
  have htarget : denseKey target = (rowEquiv (b, j), q) := denseKey.apply_symm_apply _
  have htp : (permIndex 7) target.1 = rowEquiv (b, j) := congrArg Prod.fst htarget
  have htq : twistIndex target.2 = q := congrArg Prod.snd htarget
  have hsource : predecessor t b j = (denseKey k).1 := by
    apply Fin.ext
    have he := beq_iff_eq.mp (List.all_eq_true.mp hp j (List.mem_finRange j))
    rw [he, ← htp, densePermStep_correct]
    rfl
  obtain ⟨hvalid, hq⟩ := Bool.and_eq_true_iff.mp hr
  have hrq : routeIndex (routes t) q.val = (denseKey k).2.val := by
    have he := beq_iff_eq.mp (List.all_eq_true.mp hq q (List.mem_finRange q))
    rw [he, ← htq, denseTwistStep_correct]
    rfl
  have hstages (s : BitRouteStage) (hs : s ∈ routes t) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp hvalid s hs)
  dsimp only [pulledRows] at h
  split at h
  · simp at h
  · rw [applyRowsRoute_testBit 1024 72 (routes t)
      (fun s hs => (hstages s hs).1) (fun s hs => of_decide_eq_true (hstages s hs).2)
      _ _ _ j.isLt (by have := q.isLt; omega), hrq,
      packet_testBit _ j (by have := (denseKey k).2.isLt; omega), hsource] at h
    exact h

private def RowSound (d : Nat) (layer : RowLayer) : Prop :=
  ∀ (p : Fin 5040) (q : Fin 729), (rowAt layer p).testBit q.val = true →
    ∃ w : List Turn, w.length ≤ d ∧ (∀ t ∈ w, t ∈ moves) ∧ Anchored (wordCornerAction w) ∧
      denseKey (encode (wordCornerAction w)) = (p, q)

private theorem startRow_sound : RowSound 0 cornerLayers[0] := by
  intro p q h
  obtain ⟨⟨b, j⟩, rfl⟩ := rowEquiv.surjective p
  rw [rowAt_testBit _ b j (q.isLt.trans (by decide))] at h
  have hz : cornerLayers[0] = Vector.ofFn (fun bi => if bi.val = 0 then 1 else 0) := rfl
  rw [hz] at h
  simp only [Vector.getElem_ofFn] at h
  split at h
  · rename_i hz
    have hb : b = 0 := Fin.ext hz
    have h0 : (2 ^ 0).testBit (1024 * j.val + q.val) = true := h
    rw [Nat.testBit_two_pow] at h0
    have hzero := of_decide_eq_true h0
    have hj : j = 0 := Fin.ext (by change j.val = 0; omega)
    have hq : q = 0 := Fin.ext (by change q.val = 0; omega)
    subst b j q
    exact ⟨[], le_rfl, by simp, ⟨rfl, rfl⟩, by decide +kernel⟩
  · simp at h

private theorem layer_sound (d : Fin 11)
    (hperm : ∀ t b, predecessorCheck t b = true) (hroute : ∀ t, routeCheck t = true)
    (hstep : ∀ b, checkedLayer d b = true)
    (previous : RowSound d.val cornerLayers[d.val]) :
    RowSound (d.val + 1) cornerLayers[d.val + 1] := by
  intro p q h
  obtain ⟨⟨b, j⟩, rfl⟩ := rowEquiv.surjective p
  let old := cornerLayers[d.val]'(by have := d.isLt; omega)
  let new := cornerLayers[d.val + 1]'(by have := d.isLt; omega)
  have qb : q.val < 1024 := q.isLt.trans (by decide)
  have hs : (layerPacket new b).testBit (1024 * j.val + q.val) = true := by
    rw [layerPacket, ← rowAt_testBit new b j qb]
    exact h
  have he := congrArg (fun x : Nat => x.testBit (1024 * j.val + q.val)) (beq_iff_eq.mp (hstep b))
  change ((List.finRange 9).foldl (fun acc t => acc ||| pulledRows old b t)
    (layerPacket old b)).testBit (1024 * j.val + q.val) =
      (layerPacket new b).testBit (1024 * j.val + q.val) at he
  rcases (foldl_or_testBit _ _ _ _).mp (he.trans hs) with hsame | ⟨t, _, ht⟩
  · rw [layerPacket, ← rowAt_testBit old b j qb] at hsame
    obtain ⟨w, hw, hm, ha, hk⟩ := previous _ _ hsame
    exact ⟨w, hw.trans (Nat.le_succ _), hm, ha, hk⟩
  · let target := denseKey.symm (rowEquiv (b, j), q)
    let k := step (anchorTurn (inverseAnchor t)) target
    obtain ⟨w, hw, hm, ha, hk⟩ := previous _ _
      (pullRow_correct t b j q (hperm t b) (hroute t) old ht)
    have heq : encode (wordCornerAction w) = k := denseKey.injective
      (hk.trans (Prod.eta _))
    have htmem : anchorTurn t ∈ moves := List.getElem_mem _
    refine ⟨anchorTurn t :: w, Nat.succ_le_succ hw,
      fun u hu => (List.mem_cons.mp hu).elim (fun he => he ▸ htmem) (hm u),
      anchored_comp ha (anchorTurn_anchored t), ?_⟩
    change denseKey (encode ((wordCornerAction w).comp (generatorCornerAction (anchorTurn t)))) = _
    rw [← decode_encode ha]
    change denseKey (step (anchorTurn t) (encode (wordCornerAction w))) = _
    rw [heq, step_inverseAnchor, Equiv.apply_symm_apply]

private theorem verifiedLayers (n : Nat) (hn : n ≤ 11) :
    RowSound n (cornerLayers[n]'(by omega)) := by
  induction n with
  | zero => exact startRow_sound
  | succ n ih =>
    let d : Fin 11 := ⟨n, by omega⟩
    exact layer_sound d allPredecessors_checked allRoutes_checked (allLayers_checked d) (ih (by omega))

/-- An anchored corner state marked in layer `n` has a word of length at most `n`. -/
theorem word_of_layer (n : Nat) (hn : n ≤ 11) (a : CornerAction) (ha : Anchored a)
    (h : (rowAt (getElem cornerLayers n (by omega)) (denseKey (encode a)).1).testBit
      (denseKey (encode a)).2.val = true) :
    ∃ w : List Turn, w.length ≤ n ∧ wordCornerAction w = a := by
  obtain ⟨w, hw, _, hanchored, he⟩ := verifiedLayers n hn _ _ h
  exact ⟨w, hw, encode_injective hanchored ha (denseKey.injective he)⟩

/-- The eleven-turn layer contains every anchored corner state. -/
theorem full_layer_bit (p : Fin 5040) (q : Fin 729) :
    (rowAt cornerLayers[11] p).testBit q.val = true := by
  obtain ⟨⟨b, j⟩, rfl⟩ := rowEquiv.surjective p
  rw [rowAt_testBit _ b j (q.isLt.trans (by decide))]
  have he : cornerLayers[11] = Vector.replicate 70 (spreadRows 1024 72 (2 ^ 729 - 1)) := rfl
  rw [he, Vector.getElem_replicate, spreadRows_testBit 1024 72 _ j.val q.val j.isLt
    (q.isLt.trans (by decide)), Nat.testBit_two_pow_sub_one]
  exact decide_eq_true q.isLt

/-- Every anchored corner state has a word of length at most eleven using
only turns that fix the anchor. -/
theorem existsWordUsingMoves (p : Fin 5040) (q : Fin 729) :
    ∃ w : List Turn, w.length ≤ 11 ∧ (∀ t ∈ w, t ∈ moves) ∧
      denseKey (encode (wordCornerAction w)) = (p, q) := by
  obtain ⟨w, hw, hm, _, he⟩ := verifiedLayers 11 le_rfl _ _ (full_layer_bit p q)
  exact ⟨w, hw, hm, he⟩

end Rubik.Cube.Odd.HTM.CornerAnchor
