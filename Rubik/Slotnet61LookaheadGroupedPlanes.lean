module

public import Rubik.Slotnet61LookaheadPacketUse
public import Rubik.Slotnet61LookaheadReplay
import Mathlib.Tactic

/-! Check that each shared splitter separates the two groups for every cut. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Grouped

open Network PackedChoose

def slot (lo mid hi : Bool) : Fin 8 :=
  ⟨lo.toNat + 2 * mid.toNat + 4 * hi.toNat, by cases lo <;> cases mid <;> cases hi <;> decide⟩

theorem slot_testBit (j : Fin 8) :
    slot (j.val.testBit 0) (j.val.testBit 1) (j.val.testBit 2) = j :=
  (by decide : ∀ j : Fin 8, slot (j.val.testBit 0) (j.val.testBit 1) (j.val.testBit 2) = j) j

def select8 (lo mid hi : Nat) (data : Fin 8 → Nat) : Nat :=
  selectPlane hi
    (selectPlane mid (selectPlane lo (data 0) (data 1)) (selectPlane lo (data 2) (data 3)))
    (selectPlane mid (selectPlane lo (data 4) (data 5)) (selectPlane lo (data 6) (data 7)))

theorem select8_bit (lo mid hi : Nat) (data : Fin 8 → Nat) (i : Nat) :
    (select8 lo mid hi data).testBit i =
      (data (slot (lo.testBit i) (mid.testBit i) (hi.testBit i))).testBit i := by
  simp only [select8, testBit_selectPlane]
  cases lo.testBit i <;> cases mid.testBit i <;> cases hi.testBit i <;> rfl

def markedInput : Nat := firstInitial 0 (· < 2)

def markedOutput : Nat := targetPlanes firstPacketSize ((· < 2) ∘ firstPacketTarget)

noncomputable def splitInput (x : Fin firstPacketSize) : Fin 24 → Sum (Fin 8) (Fin 16) :=
  fun i => orderedWires (n := 8) (m := 16) (unrank 24 8 (x.cast firstPacketSize_eq)) i

theorem splitInput_palette (j : Fin paletteSize) (x : Fin firstPacketSize) (r : RightColoring) (i : Fin 24) :
    firstCode ((firstDomain ((j, x), r)).val i) =
      (splitInput x i).elim (fun k => if (paletteMask j.val).getLsbD k.val then 0 else 1) (fun _ => 2) := by
  rw [firstDomain_def, ordinalColoring_apply]
  change firstCode ((splitInput x i).elim
    (paletteOrdinal (by decide : (0 : Color) ≠ 1) j).val r.val) = _
  cases splitInput x i with
  | inl k => simp only [Sum.elim_inl, paletteOrdinal_apply]; split <;> rfl
  | inr k => exact firstCode_tail r k

theorem markedInput_lane (x : Fin firstPacketSize) :
    readLane firstPacketSize x.val markedInput = fun i => (splitInput x i).elim (fun _ => true) (fun _ => false) := by
  unfold markedInput
  rw [show (0 : Nat) = (⟨0, by decide⟩ : Fin paletteSize).val from rfl,
    readLane_firstInitial (⟨0, by decide⟩, x) referenceTail]
  funext i
  rw [Function.comp_apply, Function.comp_apply, splitInput_palette]
  cases splitInput x i with
  | inl k => simp only [Sum.elim_inl]; split <;> decide
  | inr k => rfl

structure Bank where
  split : Fin 8 → List Nat
  selector : Fin paletteSize → Fin 3 → Nat

/-- The group indicator suffices to check separation for all palettes. -/
structure Bank.Prepared (b : Bank) : Prop where
  lengths : ∀ s, (b.split s).length = 24
  marked : ∀ s, runPacked firstPacketSize refinedSplit24 (b.split s) markedInput = markedOutput

/-- Selector changes do not affect the shared splitter checks. -/
theorem Bank.Prepared.withSelector {b : Bank} (h : b.Prepared)
    (selector : Fin paletteSize → Fin 3 → Nat) : ({b with selector := selector} : Bank).Prepared :=
  ⟨h.lengths, h.marked⟩

def Bank.choose (b : Bank) (j : Fin paletteSize) (x : Fin firstPacketSize) : Fin 8 :=
  slot ((b.selector j 0).testBit x.val) ((b.selector j 1).testBit x.val) ((b.selector j 2).testBit x.val)

def Bank.prefix (b : Bank) (j : Fin paletteSize) : List Nat :=
  List.ofFn fun k : Fin 24 =>
    select8 (b.selector j 0) (b.selector j 1) (b.selector j 2) (fun s => (b.split s)[k.val]?.getD 0)

theorem Bank.prefix_length (b : Bank) (j : Fin paletteSize) : (b.prefix j).length = 24 := by
  simp [Bank.prefix]

theorem Bank.laneWord_prefix {b : Bank} (hb : b.Prepared) (j : Fin paletteSize) (x : Fin firstPacketSize) :
    laneWord (b.prefix j) x.val = laneWord (b.split (b.choose j x)) x.val := by
  apply List.ext_getElem
  · simp [laneWord, b.prefix_length, hb.lengths]
  · intro k hk hl
    have hh : k < (b.split (b.choose j x)).length := by simpa only [laneWord, List.length_map] using hl
    simp only [laneWord, List.getElem_map, Bank.prefix, List.getElem_ofFn, select8_bit]
    change ((b.split (b.choose j x))[k]?.getD 0).testBit x.val = _
    rw [List.getElem?_eq_getElem hh, Option.getD_some]

end Rubik.Cube.Slotnet61.Lookahead.Grouped
