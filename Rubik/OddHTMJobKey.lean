module

public import Rubik.OddHTMCornerModel
public meta import Rubik.OddHTMCornerModel
public import Rubik.OddHTMPackedEdges
import Mathlib.Tactic

/-! A coset job can be identified by the packed edge key and seven corner twists. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def cornerTwistKey (w : List Turn) : Fin 7 → CornerTwist :=
  fun i => (cornerOccupants w).twist i.castSucc

def jobKey (w : List Turn) : CoverKey × (Fin 7 → CornerTwist) :=
  ((wordEdgePattern w).coverKey, cornerTwistKey w)

theorem cornerTwistKey_eq {v w : List Turn} (h : cornerTwistKey v = cornerTwistKey w) :
    (cornerOccupants v).twist = (cornerOccupants w).twist := by
  have hv := (cornerOccupants v).balanced
  have hw := (cornerOccupants w).balanced
  rw [Fin.sum_univ_castSucc] at hv hw
  change (∑ i, cornerTwistKey v i) + _ = 0 at hv
  rw [h] at hv
  have hlast : (cornerOccupants v).twist (Fin.last 7) = (cornerOccupants w).twist (Fin.last 7) :=
    add_left_cancel (hv.trans hw.symm)
  funext i
  refine Fin.lastCases hlast (fun j => congrFun h j) i

private theorem edgeLabel_of_masks {p q : EdgePattern} (h : p.coverKey = q.coverKey)
    (e : EdgeSticker) : p.label e = q.label e := by
  have hfamily := congrArg (fun key : CoverKey => key.1.getLsbD e.1.val) h
  have hflip := congrArg (fun key : CoverKey => key.2.getLsbD e.1.val) h
  change (packFamily p .y).getLsbD e.1.val = (packFamily q .y).getLsbD e.1.val at hfamily
  change (packFlips p).getLsbD e.1.val = (packFlips q).getLsbD e.1.val at hflip
  rw [packFamily_bit, packFamily_bit] at hfamily
  rw [packFlips_bit, packFlips_bit] at hflip
  have hf : (p e.1).2 = (q e.1).2 := by
    generalize (p e.1).2 = a at hflip ⊢
    generalize (q e.1).2 = b at hflip ⊢
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction
  have hm : ((p e.1).1 = .y) ↔ ((q e.1).1 = .y) := by
    exact Iff.of_eq (by simpa only [beq_iff_eq] using congrArg (· = true) hfamily)
  change (if (p e.1).1 = .y then
    if e.2 + (p e.1).2 = 0 then some Axis.x else some Axis.z
    else if e.2 + (p e.1).2 = 0 then some Axis.y else none) =
    (if (q e.1).1 = .y then
    if e.2 + (q e.1).2 = 0 then some Axis.x else some Axis.z
    else if e.2 + (q e.1).2 = 0 then some Axis.y else none)
  rw [hf]
  simp only [hm]

theorem wordEdgePattern_label (w : List Turn) (e : EdgeSticker) :
    (wordEdgePattern w).label e = phaseLabel ((eval action w).symm (edgeSticker e)) :=
  edgePhaseLabel_occupants w e

private def modeledStickers : List (Sticker 0) :=
  (edgeStickers.map edgeSticker ++ cornerStickers.map cornerSticker) ++ faces.map faceCenter

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem modeledStickers_check :
    (referenceStickers.all fun s => modeledStickers.any fun t => t.val == s.val) = true := by
  decide +kernel

private theorem sticker_cases (s : Sticker 0) :
    (∃ e, edgeSticker e = s) ∨ (∃ c, cornerSticker c = s) ∨ (∃ f, faceCenter f = s) := by
  obtain ⟨t, ht, he⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp modeledStickers_check s (mem_referenceStickers s))
  have ht' : t = s := Subtype.ext (beq_iff_eq.mp he)
  subst s
  simp only [modeledStickers, List.mem_append, List.mem_map] at ht
  rcases ht with (⟨e, _, rfl⟩ | ⟨c, _, rfl⟩) | ⟨f, _, rfl⟩
  · exact .inl ⟨e, rfl⟩
  · exact .inr (.inl ⟨c, rfl⟩)
  · exact .inr (.inr ⟨f, rfl⟩)

private theorem action_fixes_center (t : Turn) (f : Face) : action t (faceCenter f) = faceCenter f := by
  obtain ⟨⟨a, b⟩, θ⟩ := t
  obtain ⟨c, d⟩ := f
  cases a <;> cases b <;> cases θ <;> cases c <;> cases d <;> rfl

theorem word_fixes_centers (w : List Turn) (f : Face) : eval action w (faceCenter f) = faceCenter f := by
  induction w with
  | nil => rfl
  | cons t w ih => rw [eval_cons, Equiv.Perm.mul_apply, action_fixes_center, ih]

theorem phaseOne_of_jobKey_eq {v w : List Turn} (h : jobKey v = jobKey w) :
    phaseOne (eval action v) = phaseOne (eval action w) := by
  unfold phaseOne
  apply List.map_congr_left
  intro s _
  rcases sticker_cases s with ⟨e, rfl⟩ | ⟨c, rfl⟩ | ⟨f, rfl⟩
  · rw [← wordEdgePattern_label, ← wordEdgePattern_label]
    exact edgeLabel_of_masks (congrArg Prod.fst h) e
  · rw [← cornerPhaseLabel_occupants, ← cornerPhaseLabel_occupants,
      cornerTwistKey_eq (congrArg Prod.snd h)]
  · have hfix (u : List Turn) : (eval action u).symm (faceCenter f) = faceCenter f :=
      (Equiv.symm_apply_eq _).mpr (word_fixes_centers u f).symm
    rw [hfix, hfix]

end Rubik.Cube.Odd.HTM
