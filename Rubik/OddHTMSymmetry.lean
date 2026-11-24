module

public import Rubik.OddHTMCoset
public meta import Rubik.OddHTMCoset
import Mathlib.Tactic

/-! The 48 spatial symmetries preserve the half-turn move budget. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def mirrorFace : Face → Face
  | (.x, b) => (.x, !b)
  | (.y, b) => (.y, b)
  | (.z, b) => (.z, b)

def mirrorSlot (s : Slot 0) : Slot 0 :=
  ((reflect s.1.1, s.1.2), mirrorFace s.2)

theorem onSurface_mirror (s : Slot 0) (hs : OnSurface s) : OnSurface (mirrorSlot s) := by
  rcases s with ⟨⟨x, y, z⟩, a, b⟩
  cases a <;> simp_all [OnSurface, mirrorSlot, mirrorFace, coordinate, reflect, Cube.reflect]

theorem mirrorSlot_involution (s : Slot 0) : mirrorSlot (mirrorSlot s) = s := by
  rcases s with ⟨⟨x, y, z⟩, a, b⟩
  cases a <;> simp [mirrorSlot, mirrorFace]

def mirror : PositionPerm where
  toFun s := ⟨mirrorSlot s.val, onSurface_mirror s.val s.property⟩
  invFun s := ⟨mirrorSlot s.val, onSurface_mirror s.val s.property⟩
  left_inv s := Subtype.ext (mirrorSlot_involution s.val)
  right_inv s := Subtype.ext (mirrorSlot_involution s.val)

def symmetries : List PositionPerm :=
  let rs := orientations.map rotation
  rs ++ rs.map (fun r => r * mirror)

set_option maxRecDepth 4096 in
theorem symmetries_size :
    (symmetries.map stickerSignature).eraseDups.length = 48 ∧ symmetries.length = 48 := by
  decide +native

private def symmetryCheck : Bool :=
  symmetries.all fun s => turns.all fun t =>
    let target := stickerSignature (s * action t * s⁻¹)
    turns.any fun u => stickerSignature (action u) == target

set_option maxRecDepth 4096 in
private theorem symmetryCheck_correct : symmetryCheck = true := by decide +native

set_option maxRecDepth 4096 in
private theorem symmetryInverseCheck :
    (symmetries.all fun s => symmetries.any
      fun r => stickerSignature r == stickerSignature s⁻¹) = true := by
  decide +native

theorem symmetries_inv {s : PositionPerm} (hs : s ∈ symmetries) : s⁻¹ ∈ symmetries := by
  obtain ⟨r, hr, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp symmetryInverseCheck s hs)
  exact (stickerSignature_inj (beq_iff_eq.mp he)) ▸ hr

theorem action_conjugate {s : PositionPerm} (hs : s ∈ symmetries) (t : Turn) :
    ∃ u : Turn, action u = s * action t * s⁻¹ := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp symmetryCheck_correct s hs) t (mem_turns t)
  obtain ⟨u, _, he⟩ := List.any_eq_true.mp h
  exact ⟨u, stickerSignature_inj (beq_iff_eq.mp he)⟩

theorem word_conjugate {s : PositionPerm} (hs : s ∈ symmetries) (w : List Turn) :
    ∃ v : List Turn, v.length = w.length ∧ eval action v = s * eval action w * s⁻¹ := by
  induction w with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons t w ih =>
    obtain ⟨v, hv, he⟩ := ih
    obtain ⟨u, hu⟩ := action_conjugate hs t
    refine ⟨u :: v, congrArg Nat.succ hv, ?_⟩
    rw [eval_cons, eval_cons, he, hu]
    group

theorem solvedBy_conjugate {s p : PositionPerm} {k : ℕ}
    (hs : s ∈ symmetries) (hp : SolvedBy k p) : SolvedBy k (s * p * s⁻¹) := by
  obtain ⟨w, hl, he⟩ := hp
  obtain ⟨v, hv, hv'⟩ := word_conjugate hs w
  refine ⟨v, hv ▸ hl, ?_⟩
  rw [hv', show s * eval action w * s⁻¹ * (s * p * s⁻¹) =
    s * (eval action w * p) * s⁻¹ by group, he]
  simp

theorem inverseTurn_action (t : Turn) : action (inverseTurn t) = (action t)⁻¹ := by
  rcases t with ⟨⟨a, side⟩, θ⟩
  have h : turn (inverseTurn ((a, side), θ)) = Odd.inverse (turn ((a, side), θ)) := by
    cases θ <;> rfl
  unfold action
  rw [h, Odd.inverse_perm]

theorem solvedBy_inverse {p : PositionPerm} {k : ℕ} (hp : SolvedBy k p) :
    SolvedBy k p⁻¹ := by
  obtain ⟨w, hl, h⟩ := hp
  refine ⟨undo inverseTurn w, by simpa using hl, ?_⟩
  rw [eval_undo action inverseTurn inverseTurn_action]
  have e : eval action w = p⁻¹ := by
    have he := congrArg (fun x : PositionPerm => x * p⁻¹) h
    simpa [mul_assoc] using he
  rw [e, inv_mul_cancel]

/-- The final covering check needs a hit for one reorientation of each
reachable position, with the hit expressed in the chosen coset's coordinates. -/
theorem outerDiameter_of_symmetric_hits {k : ℕ}
    (h : ∀ w : List Turn, ∃ s ∈ symmetries, ∃ p : PositionPerm,
      CosetHit p k ((s⁻¹ * eval action w * s)⁻¹ * p)) :
    OuterDiameterLE k := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨s, hs, p, hhit⟩ := h w
  have he : p * ((s⁻¹ * eval action w * s)⁻¹ * p)⁻¹ = s⁻¹ * eval action w * s := by group
  have hp : SolvedBy k (s⁻¹ * eval action w * s) := he ▸ hhit.2
  have ht := solvedBy_conjugate hs hp
  rwa [show s * (s⁻¹ * eval action w * s) * s⁻¹ = eval action w by group] at ht

end Rubik.Cube.Odd.HTM
