module

public import Rubik.OddHTMSuperflip
import Mathlib.Tactic

/-! Reduce a shortest superflip match to a fixed axis and a fixed first turn. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.EdgeEleven

def MatchesSuperflip (w : List Turn) : Prop :=
  ∀ e : EdgeSticker, eval action w (edgeSticker e) = eval action superflip (edgeSticker e)

private def flipped (e : EdgeSticker) : EdgeSticker := (e.1, e.2 + 1)

private theorem onSticker_flipped (a : EdgeAction) (e : EdgeSticker) :
    a.onSticker (flipped e) = flipped (a.onSticker e) := by
  simp only [EdgeAction.onSticker, flipped, Prod.mk.injEq, true_and]
  ac_rfl

private theorem eval_conjugate_map (f : Turn → Turn) (s : PositionPerm)
    (hf : ∀ t, action (f t) = s * action t * s⁻¹) (w : List Turn) :
    eval action (w.map f) = s * eval action w * s⁻¹ := by
  induction w with
  | nil => simp
  | cons t w ih =>
    simp only [List.map_cons, eval_cons, ih, hf]
    group

private theorem conjugate_map_matches (f : Turn → Turn) {s : PositionPerm}
    (hs : s ∈ symmetries) (hf : ∀ t, action (f t) = s * action t * s⁻¹)
    {w : List Turn} (hw : MatchesSuperflip w) : MatchesSuperflip (w.map f) := by
  intro e
  let e' := (symmetryEdgeAction s⁻¹ (symmetries_inv hs)).onSticker e
  have ha := verifiedEdgeAction_apply _ (List.all_eq_true.mp symmetryEdgeCheck_correct (s⁻¹)
    (symmetries_inv hs)) e
  change edgeSticker e' = s.symm (edgeSticker e) at ha
  have hb := verifiedEdgeAction_apply s (List.all_eq_true.mp symmetryEdgeCheck_correct s hs) e'
  have hb' := verifiedEdgeAction_apply s (List.all_eq_true.mp symmetryEdgeCheck_correct s hs) (flipped e')
  have he : (symmetryEdgeAction s hs).onSticker e' = e := by
    apply (show Function.LeftInverse edgeCode edgeSticker from edgeCode_sticker).injective
    rw [show edgeSticker ((symmetryEdgeAction s hs).onSticker e') = s (edgeSticker e') from hb,
      ha, Equiv.apply_symm_apply]
  rw [eval_conjugate_map f s hf, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    show (s⁻¹ : PositionPerm) (edgeSticker e) = edgeSticker e' from ha.symm,
    hw e', superflip_edges, superflip_edges]
  change s (edgeSticker (flipped e')) = edgeSticker (flipped e)
  change edgeSticker ((symmetryEdgeAction s hs).onSticker (flipped e')) = _ at hb'
  rw [← hb', onSticker_flipped, he]

private def cycleTurn (t : Turn) : Turn := ((cycleAxis t.1.1, t.1.2), t.2)

private def mirrorTurn (t : Turn) : Turn :=
  (mirrorFace t.1, if t.1.1 = .x then t.2 else (inverseTurn t).2)

set_option maxRecDepth 8192 in
private theorem action_cycleTurn (t : Turn) :
    action (cycleTurn t) = axisCycle * action t * axisCycle⁻¹ := by
  apply stickerSignature_inj
  apply beq_iff_eq.mp
  rcases t with ⟨⟨a,b⟩,θ⟩
  cases a <;> cases b <;> cases θ <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem action_mirrorTurn (t : Turn) :
    action (mirrorTurn t) = mirror * action t * mirror⁻¹ := by
  apply stickerSignature_inj
  apply beq_iff_eq.mp
  rcases t with ⟨⟨a,b⟩,θ⟩
  cases a <;> cases b <;> cases θ <;> decide +kernel

private theorem mirror_mem : mirror ∈ symmetries := by
  apply List.mem_append.mpr
  right
  refine List.mem_map.mpr ⟨1, ?_, one_mul _⟩
  exact List.mem_map.mpr ⟨[], by simp [orientations], by simp [rotation]⟩

private theorem cycle_quarterOn (a : Axis) (t : Turn) :
    quarterOn (cycleAxis a) (cycleTurn t) = quarterOn a t := by
  rcases t with ⟨⟨b,s⟩,θ⟩
  cases a <;> cases b <;> cases s <;> cases θ <;> decide

private theorem mirror_quarterOn (a : Axis) (t : Turn) :
    quarterOn a (mirrorTurn t) = quarterOn a t := by
  rcases t with ⟨⟨b,s⟩,θ⟩
  cases a <;> cases b <;> cases s <;> cases θ <;> decide

private theorem cycle_matches {w : List Turn} (h : MatchesSuperflip w) :
    MatchesSuperflip (w.map cycleTurn) :=
  conjugate_map_matches cycleTurn axisCycle_mem action_cycleTurn h

private theorem mirror_matches {w : List Turn} (h : MatchesSuperflip w) :
    MatchesSuperflip (w.map mirrorTurn) :=
  conjugate_map_matches mirrorTurn mirror_mem action_mirrorTurn h

private theorem cycle_count (w : List Turn) (a : Axis) :
    (w.map cycleTurn).countP (quarterOn (cycleAxis a)) = w.countP (quarterOn a) := by
  rw [List.countP_map]
  congr 1
  funext t
  exact cycle_quarterOn a t

private theorem mirror_count (w : List Turn) (a : Axis) :
    (w.map mirrorTurn).countP (quarterOn a) = w.countP (quarterOn a) := by
  rw [List.countP_map]
  congr 1
  funext t
  exact mirror_quarterOn a t

private theorem cyclic_matches (u v : List Turn) (h : MatchesSuperflip (u ++ v)) :
    MatchesSuperflip (v ++ u) := by
  intro e
  let e' := (wordEdgeAction (undo inverseTurn u)).onSticker e
  have ha := wordEdgeAction_apply (undo inverseTurn u) e
  rw [eval_undo action inverseTurn inverseTurn_action] at ha
  change edgeSticker e' = (eval action u).symm (edgeSticker e) at ha
  have hb : eval action u (edgeSticker e') = edgeSticker e := by rw [ha, Equiv.apply_symm_apply]
  have hd := h e'
  rw [eval_append, Equiv.Perm.mul_apply, hb, superflip_edges] at hd
  have he : (wordEdgeAction u).onSticker e' = e := by
    apply (show Function.LeftInverse edgeCode edgeSticker from edgeCode_sticker).injective
    rw [wordEdgeAction_apply, hb]
  rw [eval_append, Equiv.Perm.mul_apply, hd, superflip_edges]
  change eval action u (edgeSticker (flipped e')) = edgeSticker (flipped e)
  rw [← wordEdgeAction_apply, onSticker_flipped, he]

private theorem exists_major_x {w : List Turn} (hlen : w.length ≤ 11) (h : MatchesSuperflip w) :
    ∃ v : List Turn, v.length = w.length ∧ MatchesSuperflip v ∧ v.countP (quarterOn .x) = 4 := by
  rcases (superflip_turn_counts hlen h).1 with hx | hy | hz
  · exact ⟨w, rfl, h, hx.1⟩
  · refine ⟨(w.map cycleTurn).map cycleTurn, by simp, cycle_matches (cycle_matches h), ?_⟩
    exact (cycle_count (w.map cycleTurn) .z).trans ((cycle_count w .y).trans hy.2.1)
  · exact ⟨w.map cycleTurn, by simp, cycle_matches h, (cycle_count w .z).trans hz.2.2⟩

private def secondMirrorTurn (t : Turn) : Turn :=
  cycleTurn (mirrorTurn (cycleTurn (cycleTurn t)))

private theorem secondMirror_matches {w : List Turn} (h : MatchesSuperflip w) :
    MatchesSuperflip (w.map secondMirrorTurn) := by
  change MatchesSuperflip (w.map fun t => cycleTurn (mirrorTurn (cycleTurn (cycleTurn t))))
  simpa only [List.map_map, Function.comp_def]
    using cycle_matches (mirror_matches (cycle_matches (cycle_matches h)))

private theorem secondMirror_count (w : List Turn) :
    (w.map secondMirrorTurn).countP (quarterOn .x) = w.countP (quarterOn .x) := by
  have h := (cycle_count (((w.map cycleTurn).map cycleTurn).map mirrorTurn) .z).trans
    ((mirror_count ((w.map cycleTurn).map cycleTurn) .z).trans
      ((cycle_count (w.map cycleTurn) .y).trans (cycle_count w .x)))
  change (w.map fun t => cycleTurn (mirrorTurn (cycleTurn (cycleTurn t)))).countP
    (quarterOn .x) = w.countP (quarterOn .x)
  simpa only [List.map_map, Function.comp_def, cycleAxis] using h

def firstTurn : Turn := ((.x, true), .positive)

private theorem fix_first {w : List Turn} (h : MatchesSuperflip w) (hc : w.countP (quarterOn .x) = 4) :
    ∃ v : List Turn, (firstTurn :: v).length = w.length ∧ MatchesSuperflip (firstTurn :: v) ∧
      (firstTurn :: v).countP (quarterOn .x) = 4 := by
  have hp : 0 < w.countP (quarterOn .x) := by omega
  obtain ⟨t, ht, hq⟩ := List.countP_pos_iff.mp hp
  obtain ⟨left, right, rfl⟩ := List.append_of_mem ht
  have hm := cyclic_matches left (t :: right) h
  have hl : (t :: (right ++ left)).length = (left ++ t :: right).length := by
    simp only [List.length_append, List.length_cons]
    omega
  have hk : (t :: (right ++ left)).countP (quarterOn .x) = 4 := by
    rw [← hc]
    simp only [List.countP_append, List.countP_cons]
    omega
  rcases t with ⟨⟨axis,side⟩,θ⟩
  have ht' := of_decide_eq_true hq
  change axis = .x ∧ θ ≠ Angle.half at ht'
  rcases ht' with ⟨rfl, hn⟩
  let rest := right ++ left
  cases side <;> cases θ
  · exact ⟨rest.map mirrorTurn, by simpa only [List.map_cons, List.length_map, List.length_cons]
        using hl, by exact mirror_matches hm, by exact (mirror_count _ .x).trans hk⟩
  · exact (hn rfl).elim
  · exact ⟨(rest.map mirrorTurn).map secondMirrorTurn,
        by simpa only [List.map_cons, List.length_map, List.length_cons] using hl,
        by exact secondMirror_matches (mirror_matches hm),
        by exact (secondMirror_count _).trans ((mirror_count _ .x).trans hk)⟩
  · exact ⟨rest, hl, hm, hk⟩
  · exact (hn rfl).elim
  · exact ⟨rest.map secondMirrorTurn, by simpa only [List.map_cons, List.length_map, List.length_cons]
        using hl, by exact secondMirror_matches hm, by exact (secondMirror_count _).trans hk⟩

private theorem distinct_face_chain (w : List Turn)
    (hmin : ∀ v : List Turn, eval action v = eval action w → w.length ≤ v.length) :
    w.IsChain (fun a b => a.1 ≠ b.1) := by
  induction w with
  | nil => exact List.IsChain.nil
  | cons a tail ih =>
    have htail := ih fun v hv => by
      have he : eval action (a :: v) = eval action (a :: tail) := by rw [eval_cons, eval_cons, hv]
      have hm := hmin (a :: v) he
      exact Nat.le_of_succ_le_succ hm
    cases tail with
    | nil => exact List.IsChain.singleton _
    | cons b rest =>
      apply List.isChain_cons_cons.mpr
      refine ⟨?_, htail⟩
      intro hab
      have he : eval action (fuse a b ++ rest) = eval action (a :: b :: rest) := by
        rw [eval_append, fuse_eval hab, eval_cons, eval_cons, mul_assoc]
      have hl := hmin (fuse a b ++ rest) he
      rw [List.length_append, List.length_cons, List.length_cons] at hl
      have hf := fuse_length a b
      omega

theorem exists_normalized_superflip {w : List Turn} (hlen : w.length ≤ 11)
    (h : MatchesSuperflip w) :
    ∃ v : List Turn, let u := firstTurn :: v
      u.length ≤ 11 ∧ MatchesSuperflip u ∧
      u.IsChain (fun a b => a.1 ≠ b.1) ∧
      u.countP (quarterOn .x) = 4 ∧ u.countP (quarterOn .y) = 3 ∧
      u.countP (quarterOn .z) = 3 ∧ u.countP (fun t => t.2 == Angle.half) ≤ 1 := by
  classical
  let ExistsAt (n : Nat) := ∃ a : List Turn, a.length = n ∧ MatchesSuperflip a
  have hn : ∃ n, ExistsAt n := ⟨w.length, w, rfl, h⟩
  obtain ⟨base, hb, hm⟩ := Nat.find_spec hn
  have hlen' : base.length ≤ 11 := hb.trans_le ((Nat.find_min' hn ⟨w, rfl, h⟩).trans hlen)
  obtain ⟨tmp, ht, htmp, hx⟩ := exists_major_x hlen' hm
  obtain ⟨v, hv, hvm, hc⟩ := fix_first htmp hx
  have hu : (firstTurn :: v).length ≤ 11 := hv.trans_le (ht.trans_le hlen')
  have hm' : ∀ w' : List Turn, eval action w' = eval action (firstTurn :: v) →
      (firstTurn :: v).length ≤ w'.length := by
    intro w' hw'
    rw [hv, ht, hb]
    exact Nat.find_min' hn ⟨w', rfl, fun e => by rw [hw']; exact hvm e⟩
  obtain ⟨hs, hh⟩ := superflip_turn_counts hu hvm
  obtain ⟨-, hy, hz⟩ := hs.resolve_right (by rintro (h | h) <;> omega)
  exact ⟨v, hu, hvm, distinct_face_chain _ hm', hc, hy, hz, hh⟩

end Rubik.Cube.Odd.HTM.EdgeEleven
