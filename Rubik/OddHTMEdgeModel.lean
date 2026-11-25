module

public import Rubik.OddHTMSymmetry
public meta import Rubik.OddHTMSymmetry
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The edge coordinates used by the published coset cover, checked against
the three-by-three sticker action. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

abbrev EdgeIndex := Fin 12
abbrev EdgeOrientation := ZMod 2
abbrev EdgeSticker := EdgeIndex × EdgeOrientation

/-- UB, UL, UR, UF, LB, RB, LF, RF, DB, DL, DR, DF. The first
face in each frame determines its zero-orientation sticker. -/
def edgeFrames : EdgeIndex → Face × Face :=
  ![(⟨.y, true⟩, ⟨.z, false⟩), (⟨.y, true⟩, ⟨.x, false⟩),
    (⟨.y, true⟩, ⟨.x, true⟩), (⟨.y, true⟩, ⟨.z, true⟩),
    (⟨.x, false⟩, ⟨.z, false⟩), (⟨.x, true⟩, ⟨.z, false⟩),
    (⟨.x, false⟩, ⟨.z, true⟩), (⟨.x, true⟩, ⟨.z, true⟩),
    (⟨.y, false⟩, ⟨.z, false⟩), (⟨.y, false⟩, ⟨.x, false⟩),
    (⟨.y, false⟩, ⟨.x, true⟩), (⟨.y, false⟩, ⟨.z, true⟩)]

def edgeSlot (e : EdgeSticker) : Slot 0 :=
  let (f, g) := edgeFrames e.1
  let coord (a : Axis) : Coord 0 := if a = f.1 then some (0, f.2)
    else if a = g.1 then some (0, g.2) else none
  ((coord .x, coord .y, coord .z), if e.2 = 0 then f else g)

def edgeSticker (e : EdgeSticker) : Sticker 0 :=
  if h : OnSurface (edgeSlot e) then ⟨edgeSlot e, h⟩ else faceCenter (.x, true)

def edgeStickers : List EdgeSticker :=
  (List.finRange 12).flatMap fun i => [((i, 0) : EdgeSticker), (i, 1)]

theorem mem_edgeStickers (e : EdgeSticker) : e ∈ edgeStickers := by
  rcases e with ⟨i, b⟩
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  fin_cases b
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

def edgeCode (s : Sticker 0) : EdgeSticker :=
  (edgeStickers.find? fun e => (edgeSticker e).val == s.val).getD (0, 0)

def imagePiece (p : PositionPerm) (i : EdgeIndex) : EdgeIndex :=
  (edgeCode (p (edgeSticker (i, 0)))).1

def imageFlip (p : PositionPerm) (i : EdgeIndex) : EdgeOrientation :=
  (edgeCode (p (edgeSticker (i, 0)))).2

def checkEdgeAction (p : PositionPerm) : Bool :=
  (List.finRange 12).all (fun i =>
    (imagePiece p.symm (imagePiece p i) == i) &&
    (imagePiece p (imagePiece p.symm i) == i)) &&
  edgeStickers.all (fun e =>
    (edgeSticker (imagePiece p e.1, e.2 + imageFlip p e.1)).val == (p (edgeSticker e)).val) &&
  ((∑ i : EdgeIndex, imageFlip p i) == 0)

set_option maxRecDepth 8192 in
theorem generatorCheck_correct :
    (turns.all fun t => checkEdgeAction (action t)) = true := by
  decide +kernel

private theorem symmetryRows_length : symmetries.length = 48 := by decide

private def symmetryRow (i : Fin 48) : PositionPerm :=
  symmetries[i.val]'(by simpa only [symmetryRows_length] using i.isLt)

private theorem symmetries_all_of_rows {f : PositionPerm → Bool}
    (h : ∀ i, f (symmetryRow i) = true) : symmetries.all f = true := by
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  exact h ⟨i, symmetryRows_length ▸ hi⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem symmetryEdgeCheck_correct :
    symmetries.all checkEdgeAction = true := by
  apply symmetries_all_of_rows
  intro i
  fin_cases i <;> decide +kernel

structure EdgeAction where
  piece : Equiv.Perm EdgeIndex
  flip : EdgeIndex → EdgeOrientation
  even : ∑ i, flip i = 0

def EdgeAction.onSticker (a : EdgeAction) (e : EdgeSticker) : EdgeSticker :=
  (a.piece e.1, e.2 + a.flip e.1)

def EdgeAction.id : EdgeAction := ⟨1, fun _ => 0, by simp⟩

def EdgeAction.comp (a b : EdgeAction) : EdgeAction where
  piece := a.piece * b.piece
  flip i := b.flip i + a.flip (b.piece i)
  even := by
    rw [Finset.sum_add_distrib, b.even, zero_add]
    exact (Equiv.sum_comp b.piece a.flip).trans a.even

theorem EdgeAction.comp_apply (a b : EdgeAction) (e : EdgeSticker) :
    (a.comp b).onSticker e = a.onSticker (b.onSticker e) := by
  simp only [EdgeAction.comp, EdgeAction.onSticker, Equiv.Perm.mul_apply, add_assoc]

theorem imageValues (p : PositionPerm) (hp : checkEdgeAction p = true) :
    (∀ i, imagePiece p.symm (imagePiece p i) = i ∧
      imagePiece p (imagePiece p.symm i) = i) ∧
    (∀ e, edgeSticker (imagePiece p e.1, e.2 + imageFlip p e.1) = p (edgeSticker e)) ∧
    (∑ i : EdgeIndex, imageFlip p i) = 0 := by
  simp only [checkEdgeAction, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
  exact ⟨fun i => hp.1.1 i (List.mem_finRange i),
    fun e => Subtype.ext (hp.1.2 e (mem_edgeStickers e)), hp.2⟩

def verifiedEdgeAction (p : PositionPerm) (hp : checkEdgeAction p = true) : EdgeAction where
  piece :=
    ⟨imagePiece p, imagePiece p.symm,
      fun i => (imageValues p hp).1 i |>.1,
      fun i => (imageValues p hp).1 i |>.2⟩
  flip := imageFlip p
  even := (imageValues p hp).2.2

theorem verifiedEdgeAction_apply (p : PositionPerm) (hp : checkEdgeAction p = true)
    (e : EdgeSticker) :
    edgeSticker ((verifiedEdgeAction p hp).onSticker e) = p (edgeSticker e) :=
  (imageValues p hp).2.1 e

def generatorEdgeAction (t : Turn) : EdgeAction :=
  verifiedEdgeAction _ (List.all_eq_true.mp generatorCheck_correct t (mem_turns t))

def symmetryEdgeAction (s : PositionPerm) (hs : s ∈ symmetries) : EdgeAction :=
  verifiedEdgeAction s (List.all_eq_true.mp symmetryEdgeCheck_correct s hs)

def wordEdgeAction : List Turn → EdgeAction
  | [] => .id
  | t :: ts => (wordEdgeAction ts).comp (generatorEdgeAction t)

theorem wordEdgeAction_apply (w : List Turn) (e : EdgeSticker) :
    edgeSticker ((wordEdgeAction w).onSticker e) = eval action w (edgeSticker e) := by
  induction w generalizing e with
  | nil => simp [wordEdgeAction, EdgeAction.id, EdgeAction.onSticker]
  | cons t w ih =>
    rw [wordEdgeAction, EdgeAction.comp_apply, ih, eval_cons, Equiv.Perm.mul_apply]
    exact congrArg (fun s : Sticker 0 => eval action w s)
      (verifiedEdgeAction_apply _ (List.all_eq_true.mp generatorCheck_correct t (mem_turns t)) e)

set_option maxRecDepth 4096 in
private theorem edgeCodeCheck :
    (edgeStickers.all fun e => edgeCode (edgeSticker e) == e) = true := by
  decide +kernel

theorem edgeCode_sticker (e : EdgeSticker) : edgeCode (edgeSticker e) = e :=
  beq_iff_eq.mp (List.all_eq_true.mp edgeCodeCheck e (mem_edgeStickers e))

/-- The source cubie families are indexed by the axis absent from the edge's
position. The equatorial family for the published phase-one key is `Axis.y`. -/
def edgeFamily (i : EdgeIndex) : Axis :=
  let (f, g) := edgeFrames i
  if f.1 ≠ .x ∧ g.1 ≠ .x then .x else if f.1 ≠ .y ∧ g.1 ≠ .y then .y else .z

def edgePhaseLabel (e : EdgeSticker) : Option Axis :=
  if edgeFamily e.1 = .y then
    if e.2 = 0 then some .x else some .z
  else if e.2 = 0 then some .y else none

set_option maxRecDepth 4096 in
private theorem edgePhaseLabelCheck :
    (edgeStickers.all fun e => edgePhaseLabel e == phaseLabel (edgeSticker e)) = true := by
  decide +kernel

theorem edgePhaseLabel_eq (e : EdgeSticker) : edgePhaseLabel e = phaseLabel (edgeSticker e) :=
  beq_iff_eq.mp (List.all_eq_true.mp edgePhaseLabelCheck e (mem_edgeStickers e))

theorem edgeFamilies_size :
    ([Axis.x, .y, .z].map fun a => ((List.finRange 12).filter fun i => edgeFamily i == a).length) =
      [4, 4, 4] := by decide +kernel

/-- Occupants indexed by their destination edge slots, with each orientation
bit measured against the published frame. -/
def edgeOccupants (w : List Turn) : EdgeAction := wordEdgeAction (undo inverseTurn w)

theorem edgeOccupants_apply (w : List Turn) (e : EdgeSticker) :
    edgeSticker ((edgeOccupants w).onSticker e) = (eval action w).symm (edgeSticker e) := by
  unfold edgeOccupants
  rw [wordEdgeAction_apply, eval_undo action inverseTurn inverseTurn_action]
  rfl

/-- The edge component of the phase-one coloring reads only the source
families and the orientation bits. -/
theorem edgePhaseLabel_occupants (w : List Turn) (e : EdgeSticker) :
    edgePhaseLabel ((edgeOccupants w).onSticker e) =
      phaseLabel ((eval action w).symm (edgeSticker e)) := by
  rw [edgePhaseLabel_eq, edgeOccupants_apply]

def familyRepresentative : Axis → EdgeIndex
  | .x => 0
  | .y => 4
  | .z => 1

private def imageFamily (s : PositionPerm) (i : EdgeIndex) : Axis × EdgeOrientation :=
  (edgeFamily (imagePiece s i), imageFlip s i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem edgeFamilyActionCheck :
    (symmetries.all fun s => (List.finRange 12).all fun i =>
      imageFamily s i == imageFamily s (familyRepresentative (edgeFamily i))) = true := by
  apply symmetries_all_of_rows
  intro i
  fin_cases i <;> decide +kernel

/-- A symmetry's effect on the family and source flip depends only on the
source family, independent of the cubie's particular home position. -/
theorem symmetry_changes_family {s : PositionPerm} (hs : s ∈ symmetries) {i j : EdgeIndex}
    (he : edgeFamily i = edgeFamily j) :
    edgeFamily (imagePiece s i) = edgeFamily (imagePiece s j) ∧ imageFlip s i = imageFlip s j := by
  have h (k : EdgeIndex) : imageFamily s k = imageFamily s (familyRepresentative (edgeFamily k)) :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp edgeFamilyActionCheck s hs)
      k (List.mem_finRange k))
  exact Prod.mk.inj (calc
    imageFamily s i = imageFamily s (familyRepresentative (edgeFamily i)) := h i
    _ = imageFamily s (familyRepresentative (edgeFamily j)) := by rw [he]
    _ = imageFamily s j := (h j).symm)

/-- The edge data of a reoriented position can be obtained by the two
small symmetry transformations on either side of its edge data. -/
theorem conjugatedEdges_apply (s : PositionPerm) (hs : s ∈ symmetries) (w : List Turn)
    (e : EdgeSticker) :
    let view := (symmetryEdgeAction s⁻¹ (symmetries_inv hs)).comp
      ((edgeOccupants w).comp (symmetryEdgeAction s hs))
    edgeSticker (view.onSticker e) = (s⁻¹ * eval action w * s).symm (edgeSticker e) := by
  dsimp only
  rw [EdgeAction.comp_apply, EdgeAction.comp_apply]
  change edgeSticker ((verifiedEdgeAction s⁻¹ _).onSticker
    ((edgeOccupants w).onSticker ((verifiedEdgeAction s _).onSticker e))) = _
  rw [verifiedEdgeAction_apply, edgeOccupants_apply, verifiedEdgeAction_apply]
  rfl

theorem edgeOccupants_four (w : List Turn) (a : Axis) :
    (∑ i : EdgeIndex, if edgeFamily ((edgeOccupants w).piece i) = a then (1 : ℕ) else 0) = 4 := by
  let f (i : EdgeIndex) := if edgeFamily i = a then (1 : ℕ) else 0
  change (∑ i, f ((edgeOccupants w).piece i)) = 4
  rw [Equiv.sum_comp (edgeOccupants w).piece f]
  cases a <;> decide +kernel

def cycleAxis : Axis → Axis
  | .x => .y
  | .y => .z
  | .z => .x

def cycleSlot (s : Slot 0) : Slot 0 :=
  ((s.1.2.2, s.1.1, s.1.2.1), cycleAxis s.2.1, s.2.2)

theorem cycleSlot_surface (s : Slot 0) (hs : OnSurface s) : OnSurface (cycleSlot s) := by
  rcases s with ⟨⟨x, y, z⟩, a, b⟩
  cases a <;> exact hs

theorem cycleSlot_thrice (s : Slot 0) : cycleSlot (cycleSlot (cycleSlot s)) = s := by
  rcases s with ⟨⟨x, y, z⟩, a, b⟩
  cases a <;> rfl

def cycleSticker (s : Sticker 0) : Sticker 0 :=
  ⟨cycleSlot s.val, cycleSlot_surface s.val s.property⟩

/-- The axis cycle takes the up direction to the front direction and the
front direction to the right direction, preserving signs. -/
def axisCycle : PositionPerm :=
  ⟨cycleSticker, cycleSticker ∘ cycleSticker,
    fun s => Subtype.ext (cycleSlot_thrice s.val),
    fun s => Subtype.ext (cycleSlot_thrice s.val)⟩

set_option maxRecDepth 8192 in
private theorem axisCycle_check :
    (symmetries.any fun s => stickerSignature s == stickerSignature axisCycle) = true := by
  decide +kernel

theorem axisCycle_mem : axisCycle ∈ symmetries := by
  obtain ⟨s, hs, he⟩ := List.any_eq_true.mp axisCycle_check
  exact (stickerSignature_inj (beq_iff_eq.mp he)) ▸ hs

end Rubik.Cube.Odd.HTM
