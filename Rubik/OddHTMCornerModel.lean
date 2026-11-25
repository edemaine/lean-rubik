module

public import Rubik.OddHTMEdgeModel
public meta import Rubik.OddHTMEdgeModel
import Mathlib.Tactic

/-! Signed corner coordinates for the orientation component of a phase-one key. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

abbrev CornerIndex := Fin 8
abbrev CornerTwist := ZMod 3
abbrev CornerSticker := CornerIndex × CornerTwist

/-- The frames follow cubepos's UBL, URB, ULF, UFR, DLB, DBR, DFL, DRF order.
Orientation zero is the upper or lower face. -/
def cornerFrames : CornerIndex → Fin 3 → Face :=
  ![![⟨.y, true⟩, ⟨.z, false⟩, ⟨.x, false⟩],
    ![⟨.y, true⟩, ⟨.x, true⟩, ⟨.z, false⟩],
    ![⟨.y, true⟩, ⟨.x, false⟩, ⟨.z, true⟩],
    ![⟨.y, true⟩, ⟨.z, true⟩, ⟨.x, true⟩],
    ![⟨.y, false⟩, ⟨.x, false⟩, ⟨.z, false⟩],
    ![⟨.y, false⟩, ⟨.z, false⟩, ⟨.x, true⟩],
    ![⟨.y, false⟩, ⟨.z, true⟩, ⟨.x, false⟩],
    ![⟨.y, false⟩, ⟨.x, true⟩, ⟨.z, true⟩]]

def cornerSlot (e : CornerSticker) : Slot 0 :=
  let f := cornerFrames e.1
  let coord (a : Axis) : Coord 0 :=
    some (0, if a = (f 0).1 then (f 0).2 else if a = (f 1).1 then (f 1).2 else (f 2).2)
  ((coord .x, coord .y, coord .z), f ⟨e.2.val, ZMod.val_lt e.2⟩)

def cornerSticker (e : CornerSticker) : Sticker 0 :=
  if h : OnSurface (cornerSlot e) then ⟨cornerSlot e, h⟩ else faceCenter (.x, true)

def cornerStickers : List CornerSticker :=
  (List.finRange 8).flatMap fun i => [((i, 0) : CornerSticker), (i, 1), (i, 2)]

theorem mem_cornerStickers (e : CornerSticker) : e ∈ cornerStickers := by
  rcases e with ⟨i, b⟩
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_finRange i, ?_⟩
  fin_cases b
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

def cornerCode (s : Sticker 0) : CornerSticker :=
  (cornerStickers.find? fun e => (cornerSticker e).val == s.val).getD (0, 0)

theorem cornerCode_sticker (e : CornerSticker) : cornerCode (cornerSticker e) = e := by
  obtain ⟨i, b⟩ := e
  fin_cases i <;> fin_cases b <;> decide +kernel

def cornerImage (p : PositionPerm) (i : CornerIndex) : CornerSticker :=
  cornerCode (p (cornerSticker (i, 0)))

def checkCornerAction (p : PositionPerm) : Bool :=
  (List.finRange 8).all (fun i =>
    ((cornerImage p.symm (cornerImage p i).1).1 == i) &&
    ((cornerImage p (cornerImage p.symm i).1).1 == i)) &&
  cornerStickers.all (fun e =>
    let (j, b) := cornerImage p e.1
    (cornerSticker (j, e.2 + b)).val == (p (cornerSticker e)).val) &&
  ((∑ i : CornerIndex, (cornerImage p i).2) == 0)

set_option maxRecDepth 8192 in
theorem cornerGenerator_check :
    (turns.all fun t => checkCornerAction (action t)) = true := by
  decide +kernel

structure CornerAction where
  piece : Equiv.Perm CornerIndex
  twist : CornerIndex → CornerTwist
  balanced : ∑ i, twist i = 0

def CornerAction.onSticker (a : CornerAction) (e : CornerSticker) : CornerSticker :=
  (a.piece e.1, e.2 + a.twist e.1)

def CornerAction.id : CornerAction := ⟨1, fun _ => 0, by simp⟩

def CornerAction.comp (a b : CornerAction) : CornerAction where
  piece := a.piece * b.piece
  twist i := b.twist i + a.twist (b.piece i)
  balanced := by
    rw [Finset.sum_add_distrib, b.balanced, zero_add]
    exact (Equiv.sum_comp b.piece a.twist).trans a.balanced

theorem CornerAction.comp_apply (a b : CornerAction) (e : CornerSticker) :
    (a.comp b).onSticker e = a.onSticker (b.onSticker e) := by
  simp only [CornerAction.comp, CornerAction.onSticker, Equiv.Perm.mul_apply, add_assoc]

theorem cornerImageValues (p : PositionPerm) (hp : checkCornerAction p = true) :
    (∀ i, (cornerImage p.symm (cornerImage p i).1).1 = i ∧
      (cornerImage p (cornerImage p.symm i).1).1 = i) ∧
    (∀ e, cornerSticker ((cornerImage p e.1).1, e.2 + (cornerImage p e.1).2) =
      p (cornerSticker e)) ∧
    (∑ i : CornerIndex, (cornerImage p i).2) = 0 := by
  simp only [checkCornerAction, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
  exact ⟨fun i => hp.1.1 i (List.mem_finRange i),
    fun e => Subtype.ext (hp.1.2 e (mem_cornerStickers e)), hp.2⟩

def generatorCornerAction (t : Turn) : CornerAction :=
  let p := action t
  let h := cornerImageValues p (List.all_eq_true.mp cornerGenerator_check t (mem_turns t))
  ⟨⟨(cornerImage p · |>.1), (cornerImage p.symm · |>.1),
    (h.1 · |>.1), (h.1 · |>.2)⟩, (cornerImage p · |>.2), h.2.2⟩

theorem generatorCornerAction_apply (t : Turn) (e : CornerSticker) :
    cornerSticker ((generatorCornerAction t).onSticker e) = action t (cornerSticker e) :=
  (cornerImageValues _ (List.all_eq_true.mp cornerGenerator_check t (mem_turns t))).2.1 e

def wordCornerAction : List Turn → CornerAction
  | [] => .id
  | t :: ts => (wordCornerAction ts).comp (generatorCornerAction t)

theorem wordCornerAction_apply (w : List Turn) (e : CornerSticker) :
    cornerSticker ((wordCornerAction w).onSticker e) = eval action w (cornerSticker e) := by
  induction w generalizing e with
  | nil => simp [wordCornerAction, CornerAction.id, CornerAction.onSticker]
  | cons t w ih =>
    rw [wordCornerAction, CornerAction.comp_apply, ih, eval_cons, Equiv.Perm.mul_apply,
      generatorCornerAction_apply]

def cornerOccupants (w : List Turn) : CornerAction :=
  wordCornerAction (undo inverseTurn w)

theorem cornerOccupants_apply (w : List Turn) (e : CornerSticker) :
    cornerSticker ((cornerOccupants w).onSticker e) = (eval action w).symm (cornerSticker e) := by
  rw [cornerOccupants, wordCornerAction_apply, eval_undo action inverseTurn inverseTurn_action]
  rfl

def cornerPhaseLabel (b : CornerTwist) : Option Axis := if b = 0 then some .y else none

set_option maxRecDepth 4096 in
private theorem cornerPhaseLabel_check :
    (cornerStickers.all fun e => cornerPhaseLabel e.2 == phaseLabel (cornerSticker e)) = true := by
  decide +kernel

theorem cornerPhaseLabel_eq (e : CornerSticker) : cornerPhaseLabel e.2 = phaseLabel (cornerSticker e) :=
  beq_iff_eq.mp (List.all_eq_true.mp cornerPhaseLabel_check e (mem_cornerStickers e))

theorem cornerPhaseLabel_occupants (w : List Turn) (e : CornerSticker) :
    cornerPhaseLabel (e.2 + (cornerOccupants w).twist e.1) =
      phaseLabel ((eval action w).symm (cornerSticker e)) := by
  rw [← cornerOccupants_apply, ← cornerPhaseLabel_eq]
  rfl

end Rubik.Cube.Odd.HTM
