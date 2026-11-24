module

public import Rubik.OddReduced
public meta import Rubik.OddReduced
import Mathlib.Tactic

/-! Middle-slice turns on the three-by-three can be put into outer-turn
normal form up to one rigid cube orientation. -/

@[expose] public section

namespace Rubik.Cube.Odd

def faceCenter (f : Face) : Sticker 0 := by
  rcases f with ⟨a, b⟩
  cases a
  · exact ⟨((some (0,b), none, none), .x, b), rfl⟩
  · exact ⟨((none, some (0,b), none), .y, b), rfl⟩
  · exact ⟨((none, none, some (0,b)), .z, b), rfl⟩

def FaceCentersSolved (p : Equiv.Perm (Sticker 0)) : Prop :=
  ∀ f : Face, p (faceCenter f) = faceCenter f

private abbrev Rotation := Axis × Angle

private def rotationWord (r : Rotation) : List (Move 0) :=
  [(r.1, some (0, false), r.2), (r.1, none, r.2), (r.1, some (0, true), r.2)]

private def rotation (rs : List Rotation) : Equiv.Perm (Sticker 0) :=
  eval permutation (rs.flatMap rotationWord)

def axes : List Axis := [.x, .y, .z]
private def angles : List Angle := [.positive, .half, .negative]
def sides : List Bool := [false, true]

def faces : List Face := axes.flatMap fun a => sides.map fun b => (a,b)

def coords : List (Coord 0) := [none, some (0,false), some (0,true)]

private theorem mem_coords (c : Coord 0) : c ∈ coords := by
  rcases c with _ | ⟨d,b⟩
  · simp [coords]
  · have h : d = 0 := Fin.ext (Nat.lt_one_iff.mp d.isLt)
    cases b <;> simp [coords, h]

private theorem mem_faces (f : Face) : f ∈ faces := by
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> simp [faces, axes, sides]

private def moves : List (Move 0) :=
  axes.flatMap fun a => coords.flatMap fun c => angles.map fun θ => (a,c,θ)

private theorem mem_moves (t : Move 0) : t ∈ moves := by
  rcases t with ⟨a,c,θ⟩
  exact List.mem_flatMap.mpr ⟨a, by cases a <;> simp [axes], List.mem_flatMap.mpr
    ⟨c, mem_coords c, List.mem_map.mpr ⟨θ, by cases θ <;> simp [angles], rfl⟩⟩⟩

private def outerMoves : List (Move 0) :=
  moves.filter fun t => t.2.1.isSome

private def rotations : List Rotation := axes.flatMap fun a => angles.map fun θ => (a,θ)

private def candidates : List (List Rotation) :=
  [] :: rotations.map (fun r => [r]) ++ rotations.flatMap (fun a => rotations.map (fun b => [a,b]))

private def faceSignature (p : Equiv.Perm (Sticker 0)) : List (Slot 0) :=
  faces.map fun f => (p (faceCenter f)).val

private def orientations : List (List Rotation) :=
  candidates.eraseDupsBy (fun r s => faceSignature (rotation r) == faceSignature (rotation s))

def slots : List (Slot 0) := do
  let x ← coords
  let y ← coords
  let z ← coords
  let f ← faces
  return ((x,y,z),f)

/-- The 54 stickers of the fixed three-by-three model. -/
def referenceStickers : List (Sticker 0) :=
  slots.filterMap fun s => if h : OnSurface s then some ⟨s,h⟩ else none

theorem mem_referenceStickers (s : Sticker 0) : s ∈ referenceStickers := by
  rcases s with ⟨⟨⟨x,y,z⟩,f⟩,hs⟩
  apply List.mem_filterMap.mpr
  refine ⟨((x,y,z),f), ?_, by simp [hs]⟩
  exact List.mem_flatMap.mpr ⟨x, mem_coords x, List.mem_flatMap.mpr
    ⟨y, mem_coords y, List.mem_flatMap.mpr ⟨z, mem_coords z,
      List.mem_flatMap.mpr ⟨f, mem_faces f, by simp⟩⟩⟩⟩

private def stickerSignature (p : Equiv.Perm (Sticker 0)) : List (Slot 0) :=
  referenceStickers.map fun s => (p s).val

private theorem stickerSignature_inj : Function.Injective stickerSignature := by
  intro p q h
  apply Equiv.ext
  intro s
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (mem_referenceStickers s)
  have hv := congrArg (fun v : List (Slot 0) => v[i]?) h
  apply Subtype.ext
  simpa only [stickerSignature, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, he,
    Option.some.injEq] using hv

private def shortOuters : List (List (Move 0)) :=
  [] :: outerMoves.map (fun t => [t]) ++ outerMoves.flatMap (fun a => outerMoves.map (fun b => [a,b]))

private def outerAfter (p : Equiv.Perm (Sticker 0)) (r : List Rotation) : Equiv.Perm (Sticker 0) :=
  (rotation r)⁻¹ * p

private def factor (r : List Rotation) (t : Move 0) : Option (List Rotation × List (Move 0)) := do
  let p := permutation t * rotation r
  let s ← orientations.find? fun s => faceSignature (rotation s) == faceSignature p
  let key := stickerSignature (outerAfter p s)
  let w ← shortOuters.find? fun w => stickerSignature (eval permutation w) == key
  return (s,w)

private def factorCheck : Bool :=
  orientations.all fun r => moves.all fun t => (factor r t).isSome

set_option maxRecDepth 2000 in
private theorem factors_exist : factorCheck = true := by decide +native

private theorem one_factor (r : List Rotation) (hr : r ∈ orientations) (t : Move 0) :
    ∃ s ∈ orientations, ∃ u : List (Move 0), (∀ a ∈ u, OuterTurn a) ∧
      permutation t * rotation r = rotation s * eval permutation u := by
  have ht := mem_moves t
  have h := List.all_eq_true.mp (List.all_eq_true.mp factors_exist r hr) t ht
  unfold factor at h
  cases h₁ : orientations.find? (fun s =>
    faceSignature (rotation s) == faceSignature (permutation t * rotation r)) with
  | none => simp [h₁] at h
  | some s =>
    simp only [h₁] at h
    cases h₂ : shortOuters.find? (fun u =>
      stickerSignature (eval permutation u) == stickerSignature (outerAfter (permutation t * rotation r) s)) with
    | none => simp [h₂] at h
    | some u =>
      have hmem := List.mem_of_find?_eq_some h₂
      have hs := List.mem_of_find?_eq_some h₁
      have hkey := List.find?_some h₂
      have he := stickerSignature_inj (beq_iff_eq.mp hkey)
      refine ⟨s, hs, u, ?_, ?_⟩
      · have hsupp : ∀ a ∈ u, a ∈ outerMoves := by
          intro a ha
          simp only [shortOuters, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hmem
          rcases hmem with (rfl | ⟨b,hb,rfl⟩) | ⟨b,hb,c,hc,rfl⟩
          · simp at ha
          · simpa using (List.mem_singleton.mp ha) ▸ hb
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            exact ha.elim (· ▸ hb) (· ▸ hc)
        intro a ha
        have hsome := (List.mem_filter.mp (hsupp a ha)).2
        rcases a with ⟨axis, _ | ⟨d,b⟩, angle⟩
        · simp at hsome
        · have hd : d = 0 := Fin.ext (Nat.lt_one_iff.mp d.isLt)
          exact ⟨b, by rw [hd]⟩
      · rw [he, outerAfter, ← mul_assoc, mul_inv_cancel, one_mul]


private theorem orientations_nil : ([] : List Rotation) ∈ orientations := by decide +native

private theorem orientation_unique :
    orientations.all (fun r =>
      (faceSignature (rotation r) != faceSignature 1) ||
        (stickerSignature (rotation r) == stickerSignature 1)) = true := by
  decide +native

private theorem rotation_eq_one (r : List Rotation) (hr : r ∈ orientations)
    (hc : FaceCentersSolved (rotation r)) : rotation r = 1 := by
  have hs : faceSignature (rotation r) = faceSignature 1 := by
    apply List.map_congr_left
    intro f _
    exact congrArg Subtype.val (hc f)
  have h := List.all_eq_true.mp orientation_unique r hr
  rw [hs] at h
  exact stickerSignature_inj (beq_iff_eq.mp (by simpa only [bne_self_eq_false, Bool.false_or] using h))

private theorem outer_fixes_face (t : Move 0) (ht : OuterTurn t) (f : Face) :
    permutation t (faceCenter f) = faceCenter f := by
  obtain ⟨b, hb⟩ := ht
  rcases t with ⟨a, c, θ⟩
  change c = some (0,b) at hb
  subst c
  rcases f with ⟨d, e⟩
  cases a <;> cases b <;> cases θ <;> cases d <;> cases e <;> rfl

private theorem outer_word_fixes_centers (w : List (Move 0)) (ho : ∀ t ∈ w, OuterTurn t) :
    FaceCentersSolved (eval permutation w) := by
  intro f
  induction w with
  | nil => rfl
  | cons t v ih =>
    rw [eval_cons, Equiv.Perm.mul_apply, outer_fixes_face t (ho t (by simp))]
    exact ih (fun a ha => ho a (List.mem_cons_of_mem _ ha))

private theorem orientation_form (w : List (Move 0)) :
    ∃ r ∈ orientations, ∃ u : List (Move 0), (∀ t ∈ u, OuterTurn t) ∧
      eval permutation w = rotation r * eval permutation u := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], orientations_nil, [], fun _ h => (by simp at h), rfl⟩
  | append_singleton v t ih =>
    obtain ⟨r, hr, u, hu, he⟩ := ih
    obtain ⟨s, hs, a, ha, hf⟩ := one_factor r hr t
    refine ⟨s, hs, u ++ a, ?_, ?_⟩
    · intro m hm
      exact (List.mem_append.mp hm).elim (hu m) (ha m)
    · rw [eval_append, he, eval_append, eval_cons, eval_nil, one_mul, ← mul_assoc, hf, mul_assoc]

/-- A slice scramble fixing the six reference face centers is an
outer-turn scramble. -/
theorem reduced_outer_normal_form (w : List (Move 0))
    (hc : FaceCentersSolved (eval permutation w)) :
    ∃ u : List (Move 0), (∀ t ∈ u, OuterTurn t) ∧
      eval permutation w = eval permutation u := by
  obtain ⟨r, hr, u, hu, he⟩ := orientation_form w
  have hf : FaceCentersSolved (rotation r) := by
    intro f
    have h := hc f
    rw [he, Equiv.Perm.mul_apply, outer_word_fixes_centers u hu f] at h
    exact h
  exact ⟨u, hu, by rw [he, rotation_eq_one r hr hf, one_mul]⟩

/-- After the face centers have been aligned, a certified three-by-three
diameter bound solves the corresponding stickers on every odd cube. -/
theorem solve_reduced_aligned {m k : ℕ} (hdiam : OuterDiameterLE k)
    (scramble : List (Move m))
    (hc : FaceCentersSolved (eval permutation (scramble.filterMap projectReduced))) :
    ∃ word : List (Move m), word.length ≤ k ∧ (∀ t ∈ word, OuterTurn t) ∧
      ∀ s : Sticker m, ReducedSticker s → execute word (execute scramble solved) s = solved s := by
  obtain ⟨u, hu, he⟩ := reduced_outer_normal_form _ hc
  exact solve_reduced_of_outer hdiam scramble u hu he


private def middleMoves : List (Move 0) :=
  rotations.map fun r => (r.1, none, r.2)

private def shortMiddle : List (List (Move 0)) :=
  [] :: middleMoves.map (fun t => [t]) ++ middleMoves.flatMap (fun a => middleMoves.map (fun b => [a,b]))

private def align (r : List Rotation) : Option (List (Move 0)) :=
  shortMiddle.find? fun u => faceSignature (eval permutation u * rotation r) == faceSignature 1

private theorem align_check : orientations.all (fun r => (align r).isSome) = true := by
  decide +native

private theorem align_spec (r : List Rotation) (hr : r ∈ orientations) :
    ∃ u : List (Move 0), u.length ≤ 2 ∧ (∀ t ∈ u, t.2.1 = none) ∧
      FaceCentersSolved (eval permutation u * rotation r) := by
  have h := List.all_eq_true.mp align_check r hr
  unfold align at h
  cases hu : shortMiddle.find? (fun u => faceSignature (eval permutation u * rotation r) == faceSignature 1) with
  | none => simp [hu] at h
  | some u =>
    have hm := List.mem_of_find?_eq_some hu
    have hkey := List.find?_some hu
    have heq : faceSignature (eval permutation u * rotation r) = faceSignature 1 := beq_iff_eq.mp hkey
    refine ⟨u, ?_, ?_, ?_⟩
    · simp only [shortMiddle, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hm
      rcases hm with (rfl | ⟨a, _, rfl⟩) | ⟨a, _, b, _, rfl⟩ <;> simp
    · intro t ht
      have hmem : t ∈ middleMoves := by
        simp only [shortMiddle, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hm
        rcases hm with (rfl | ⟨a, ha, rfl⟩) | ⟨a, ha, b, hb, rfl⟩
        · simp at ht
        · simpa using (List.mem_singleton.mp ht) ▸ ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          exact ht.elim (· ▸ ha) (· ▸ hb)
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hmem
      rfl
    · intro f
      obtain ⟨i, hi, hf⟩ := List.mem_iff_getElem.mp (mem_faces f)
      have hslot := congrArg (fun sig : List (Slot 0) => sig[i]?) heq
      apply Subtype.ext
      simpa only [faceSignature, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        hf, Option.some.injEq, Equiv.Perm.one_apply] using hslot

/-- The six reference face centers can be aligned with at most two middle
slice turns. -/
theorem align_reference_centers (w : List (Move 0)) :
    ∃ u : List (Move 0), u.length ≤ 2 ∧ (∀ t ∈ u, t.2.1 = none) ∧
      FaceCentersSolved (eval permutation (w ++ u)) := by
  obtain ⟨r, hr, v, hv, he⟩ := orientation_form w
  obtain ⟨u, hul, hum, hua⟩ := align_spec r hr
  refine ⟨u, hul, hum, ?_⟩
  intro f
  rw [eval_append, he, ← mul_assoc, Equiv.Perm.mul_apply, outer_word_fixes_centers v hv f]
  exact hua f

/-- The reduced pieces of any odd cube can be solved with two alignment
moves followed by at most the three-by-three face-turn diameter. -/
theorem solve_reduced {m k : ℕ} (hdiam : OuterDiameterLE k) (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ k + 2 ∧
      ∀ s : Sticker m, ReducedSticker s → execute word (execute scramble solved) s = solved s := by
  obtain ⟨u, hul, _, hua⟩ := align_reference_centers (scramble.filterMap projectReduced)
  let pre := u.map (liftReducedMove (m := m))
  have haligned : FaceCentersSolved (eval permutation ((scramble ++ pre).filterMap projectReduced)) := by
    rw [List.filterMap_append, show pre.filterMap projectReduced = u from projectReduced_lift u]
    exact hua
  obtain ⟨v, hvl, _, hv⟩ := solve_reduced_aligned hdiam (scramble ++ pre) haligned
  refine ⟨pre ++ v, ?_, ?_⟩
  · rw [List.length_append, show pre.length = u.length by simp [pre]]
    omega
  · intro s hs
    have hex : ∀ (a b : List (Move m)) (q : State m), execute (a ++ b) q = execute b (execute a q) := by
      intro a b q
      funext x
      rw [execute, eval_append]
      rfl
    rw [hex, ← hex scramble pre]
    exact hv s hs

end Rubik.Cube.Odd
