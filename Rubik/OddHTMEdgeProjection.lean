module

public import Rubik.OddHTMEdgeModel
import Mathlib.Tactic

/-! Ignore cubie identities within each group of four edges while retaining
the data needed by the published symmetry cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

abbrev EdgePattern := EdgeIndex → Axis × EdgeOrientation

def EdgeAction.pattern (a : EdgeAction) : EdgePattern :=
  fun i => (edgeFamily (a.piece i), a.flip i)

def wordEdgePattern (w : List Turn) : EdgePattern := (edgeOccupants w).pattern

def EdgePattern.Valid (p : EdgePattern) : Prop :=
  (∀ a : Axis, (∑ i : EdgeIndex, if (p i).1 = a then (1 : ℕ) else 0) = 4) ∧
    (∑ i, (p i).2) = 0

theorem wordEdgePattern_valid (w : List Turn) : (wordEdgePattern w).Valid :=
  ⟨edgeOccupants_four w, (edgeOccupants w).even⟩

def familyRepresentative : Axis → EdgeIndex
  | .x => 0
  | .y => 4
  | .z => 1

theorem edgeFamily_representative (a : Axis) : edgeFamily (familyRepresentative a) = a := by
  cases a <;> rfl

/-- Reorient an edge pattern by reading the remapped slot and updating its
source family and orientation. The inverse symmetry's action on the source
depends only on the family. -/
def reorientEdgePattern (s : PositionPerm) (hs : s ∈ symmetries)
    (p : EdgePattern) : EdgePattern :=
  let right := symmetryEdgeAction s hs
  let left := symmetryEdgeAction s⁻¹ (symmetries_inv hs)
  fun i =>
    let (family, flip) := p (right.piece i)
    let source := familyRepresentative family
    (edgeFamily (left.piece source), right.flip i + flip + left.flip source)

theorem reorientEdgePattern_comp (s : PositionPerm) (hs : s ∈ symmetries) (a : EdgeAction) :
    reorientEdgePattern s hs a.pattern =
      ((symmetryEdgeAction s⁻¹ (symmetries_inv hs)).comp (a.comp (symmetryEdgeAction s hs))).pattern := by
  funext i
  let j := a.piece ((symmetryEdgeAction s hs).piece i)
  let c := edgeFamily j
  have h := symmetry_changes_family (symmetries_inv hs)
    (show edgeFamily (familyRepresentative c) = edgeFamily j from edgeFamily_representative c)
  change
      (edgeFamily (imagePiece s⁻¹ (familyRepresentative c)),
        imageFlip s i + a.flip ((symmetryEdgeAction s hs).piece i) + imageFlip s⁻¹ (familyRepresentative c)) =
      (edgeFamily (imagePiece s⁻¹ j),
        imageFlip s i + a.flip ((symmetryEdgeAction s hs).piece i) + imageFlip s⁻¹ j)
  rw [h.1, h.2]

/-- Recover the phase-one label on each destination edge sticker using only
the edge pattern. -/
def EdgePattern.label (p : EdgePattern) (e : EdgeSticker) : Option Axis :=
  let (family, flip) := p e.1
  let b := e.2 + flip
  if family = .y then if b = 0 then some .x else some .z
  else if b = 0 then some .y else none

theorem reorientEdgePattern_label (s : PositionPerm) (hs : s ∈ symmetries) (w : List Turn)
    (e : EdgeSticker) :
    (reorientEdgePattern s hs (wordEdgePattern w)).label e =
      phaseLabel ((s⁻¹ * eval action w * s).symm (edgeSticker e)) := by
  rw [wordEdgePattern, reorientEdgePattern_comp]
  change edgePhaseLabel
    (((symmetryEdgeAction s⁻¹ (symmetries_inv hs)).comp
      ((edgeOccupants w).comp (symmetryEdgeAction s hs))).onSticker e) = _
  rw [edgePhaseLabel_eq, conjugatedEdges_apply]

end Rubik.Cube.Odd.HTM
