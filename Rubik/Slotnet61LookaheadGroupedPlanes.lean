module

public import Rubik.Slotnet61LookaheadPacketUse
public import Rubik.Slotnet61LookaheadReplay
import Mathlib.Tactic

/-! Share a splitter replay across all palettes that select the same route.
Three label planes record the original order of the eight separated wires. -/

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

def headPlane (width bits : Nat) : Nat := bits % 2 ^ (8 * width)

theorem headPlane_lane {width i : Nat} (hi : i < width) (bits : Nat) (k : Fin 8) :
    readLane width i (headPlane width bits) k = readLane width i bits (Fin.castAdd 16 k) := by
  change (bits % 2 ^ (8 * width)).testBit (k.val * width + i) = bits.testBit (k.val * width + i)
  have hk : k.val * width + i < 8 * width :=
    (Nat.add_lt_add_left hi _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ k.isLt)
  simp [Nat.testBit_mod_two_pow, hk]

def taggedInput (label : Fin 3) : Nat :=
  encodePlanes (n := 24) firstPacketSize fun wire =>
    scatterPlane (fun j => j.testBit label.val) (fun _ => false) 24 8 wire.val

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

theorem taggedInput_lane (x : Fin firstPacketSize) (label : Fin 3) :
    readLane firstPacketSize x.val (taggedInput label) =
      fun i => (splitInput x i).elim (fun k => k.val.testBit label.val) (fun _ => false) := by
  rw [taggedInput, readLane_encodePlanes x.isLt]
  funext i
  change (scatterPlane _ _ 24 8 i.val).testBit (x.cast firstPacketSize_eq).val = _
  rw [scatterPlane_unrank _ _ (x.cast firstPacketSize_eq) i]
  exact (orderedWires_scatter (n := 8) (m := 16) (unrank 24 8 (x.cast firstPacketSize_eq))
    (fun j => j.testBit label.val) (fun _ => false) i).symm

structure Bank where
  split : Fin 8 → List Nat
  labels : Fin 8 → Fin 3 → Nat
  selector : Fin paletteSize → Fin 3 → Nat

/-- The split is checked on the group indicator and on its three label planes.
These four checks certify every palette that uses the same slot. -/
structure Bank.Prepared (b : Bank) : Prop where
  lengths : ∀ s, (b.split s).length = 24
  marked : ∀ s, runPacked firstPacketSize split24 (b.split s) markedInput = markedOutput
  labels_eq : ∀ s k, headPlane firstPacketSize
    (runPacked firstPacketSize split24 (b.split s) (taggedInput k)) = b.labels s k

/-- Selector changes do not affect the shared splitter checks. -/
theorem Bank.Prepared.withSelector {b : Bank} (h : b.Prepared)
    (selector : Fin paletteSize → Fin 3 → Nat) : ({b with selector := selector} : Bank).Prepared :=
  ⟨h.lengths, h.marked, h.labels_eq⟩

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

/-- Read the selected label planes on the first eight wires. -/
def Bank.selectedLabel (b : Bank) (j : Fin paletteSize) (k : Fin 3) : Nat :=
  let w := firstPacketSize
  select8 (repeatBlock w (b.selector j 0) 8) (repeatBlock w (b.selector j 1) 8)
    (repeatBlock w (b.selector j 2) 8) (fun s => b.labels s k)

theorem Bank.selectedLabel_lane (b : Bank) (j : Fin paletteSize) (x : Fin firstPacketSize)
    (k : Fin 3) (i : Fin 8) :
    readLane firstPacketSize x.val (b.selectedLabel j k) i =
      readLane firstPacketSize x.val (b.labels (b.choose j x) k) i := by
  simp only [Bank.selectedLabel, readLane, select8_bit, repeatBlock_testBit x.isLt,
    ite_eq_left i.isLt, Bank.choose]

/-- Translate the selected wire labels into colors for a particular palette. -/
def Bank.finisherInput (b : Bank) (j : Fin paletteSize) : Nat :=
  let full := 2 ^ (8 * firstPacketSize) - 1
  select8 (b.selectedLabel j 0) (b.selectedLabel j 1) (b.selectedLabel j 2)
    (fun k => if (paletteMask j.val).getLsbD k.val then full else 0)

end Rubik.Cube.Slotnet61.Lookahead.Grouped
