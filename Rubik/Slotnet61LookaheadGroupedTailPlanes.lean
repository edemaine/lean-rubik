module

public import Rubik.Slotnet61LookaheadGroupedPlanes
import Mathlib.Tactic

/-! A bank of splitters indexed by cut alone serves all 4,900 pairs of palettes.
The split certifies the group and ordinal of each output wire. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.GroupedTail

open Network PackedChoose Grouped Rubik.PackedDigits

def selectStrict (mask off on : Nat) : Nat :=
  forceNat mask fun m =>
    if m = 0 then off else
      forceNat off fun a => forceNat on fun b => selectPlane m a b

theorem selectStrict_eq (mask off on : Nat) :
    selectStrict mask off on = selectPlane mask off on := by
  by_cases h : mask = 0 <;> simp [selectStrict, forceNat_eq, h, selectPlane]

def select8Strict (a b c : Nat) (f : Fin 8 → Nat) : Nat :=
  forceNat a fun lo => forceNat b fun mid => forceNat c fun hi =>
    selectStrict hi
      (selectStrict mid (selectStrict lo (f 0) (f 1)) (selectStrict lo (f 2) (f 3)))
      (selectStrict mid (selectStrict lo (f 4) (f 5)) (selectStrict lo (f 6) (f 7)))

theorem select8Strict_bit (a b c : Nat) (f : Fin 8 → Nat) (i : Nat) :
    (select8Strict a b c f).testBit i =
      (f (slot (a.testBit i) (b.testBit i) (c.testBit i))).testBit i := by
  simpa only [select8Strict, forceNat_eq, selectStrict_eq, select8] using select8_bit a b c f i

def slot9 (a b c d : Bool) : Fin 9 :=
  if d then 8 else (slot a b c).castSucc

def select9 (a b c d : Nat) (f : Fin 9 → Nat) : Nat :=
  selectStrict d (select8Strict a b c fun k => f k.castSucc) (f 8)

theorem select9_bit (a b c d : Nat) (f : Fin 9 → Nat) (i : Nat) :
    (select9 a b c d f).testBit i =
      (f (slot9 (a.testBit i) (b.testBit i) (c.testBit i) (d.testBit i))).testBit i := by
  simp only [select9, selectStrict_eq, testBit_selectPlane, select8Strict_bit, slot9]
  cases d.testBit i <;> rfl

def lane (z : Fin paletteSize) (x : Fin coarseSecondSize) : Fin secondPacketSize :=
  secondLanes (z, x)

theorem lane_val (z : Fin paletteSize) (x : Fin coarseSecondSize) :
    (lane z x).val = z.val * coarseSecondSize + x.val := by
  change x.val + coarseSecondSize * z.val = _
  ac_rfl

/-- Copy a cut bitmap into each right-palette block using seven-block tiles. -/
def broadcast (data : Nat) : Nat :=
  forceNat (repeatBlock coarseSecondSize data 7) fun tile =>
    repeatBlock (7 * coarseSecondSize) tile 10

theorem broadcast_bit (data : Nat) (z : Fin paletteSize) (x : Fin coarseSecondSize) :
    (broadcast data).testBit (lane z x).val = data.testBit x.val := by
  let i := (z.val % 7) * coarseSecondSize + x.val
  have hi : i < 7 * coarseSecondSize := by
    change z.val % 7 * 12870 + x.val < 7 * 12870
    have := Nat.mod_lt z.val (by decide : 0 < 7)
    have hx : x.val < 12870 := x.isLt
    omega
  have hz : z.val / 7 < 10 := by
    have hz : z.val < 70 := z.isLt
    omega
  have he : (lane z x).val = (z.val / 7) * (7 * coarseSecondSize) + i := by
    rw [lane_val]
    change z.val * 12870 + x.val = z.val / 7 * (7 * 12870) + (z.val % 7 * 12870 + x.val)
    omega
  rw [he, broadcast, forceNat_eq, repeatBlock_testBit hi, ite_eq_left hz]
  exact (repeatBlock_testBit x.isLt data (z.val % 7) 7).trans
    (ite_eq_left (Nat.mod_lt _ (by decide)))

def sideWire (side : Bool) (i : Fin 8) : Fin 16 :=
  if side then i.natAdd 8 else i.castAdd 8

abbrev Cut := Fin coarseSecondSize

noncomputable def splitInput (x : Cut) (i : Fin 16) : Sum (Fin 8) (Fin 8) :=
  orderedWires (n := 8) (m := 8) (unrank 16 8 (x.cast coarseSecondSize_eq)) i

def cutPlanes (left right : Nat → Bool) : Nat :=
  encodePlanes (n := 16) coarseSecondSize fun wire => scatterPlane left right 16 8 wire.val

theorem cutPlanes_lane (left right : Nat → Bool) (x : Cut) :
    readLane coarseSecondSize x.val (cutPlanes left right) =
      fun i => (splitInput x i).elim (fun j => left j.val) (fun j => right j.val) := by
  rw [cutPlanes, readLane_encodePlanes x.isLt]
  funext i
  change (scatterPlane left right 16 8 i.val).testBit (x.cast coarseSecondSize_eq).val = _
  rw [scatterPlane_unrank left right (x.cast coarseSecondSize_eq) i]
  exact (orderedWires_scatter (n := 8) (m := 8) (unrank 16 8 (x.cast coarseSecondSize_eq))
    left right i).symm

def marked : Nat := cutPlanes (fun _ => true) (fun _ => false)

def markedTarget : Nat := targetPlanes coarseSecondSize fun i : Fin 16 => decide (i.val < 8)

def tagged (k : Fin 3) : Nat :=
  cutPlanes (fun i => i.testBit k.val) (fun i => i.testBit k.val)

structure Bank where
  split : Fin 9 → List Nat
  label : Fin 9 → Fin 3 → Fin 16 → Nat
  selector : Fin 4 → Nat

structure Bank.Prepared (b : Bank) : Prop where
  length_eq : ∀ s, (b.split s).length = 16
  marked_eq : ∀ s, runPacked coarseSecondSize refinedSplit16 (b.split s) marked = markedTarget
  labels_eq : ∀ s k, runPacked coarseSecondSize refinedSplit16 (b.split s) (tagged k) =
    encodePlanes coarseSecondSize (b.label s k)

theorem Bank.Prepared.withSelector {b : Bank} (h : b.Prepared) (p : Fin 4 → Nat) :
    ({b with selector := p} : Bank).Prepared :=
  ⟨h.length_eq, h.marked_eq, h.labels_eq⟩

def Bank.choose (b : Bank) (i : Nat) : Fin 9 :=
  slot9 ((b.selector 0).testBit i) ((b.selector 1).testBit i)
    ((b.selector 2).testBit i) ((b.selector 3).testBit i)

def Bank.prefix (b : Bank) : List Nat :=
  List.ofFn fun k : Fin 16 =>
    select9 (b.selector 0) (b.selector 1) (b.selector 2) (b.selector 3)
      (fun s => broadcast ((b.split s)[k.val]?.getD 0))

theorem Bank.prefix_length (b : Bank) : b.prefix.length = 16 := by simp [Bank.prefix]

theorem Bank.laneWord_prefix {b : Bank} (hb : b.Prepared) (z : Fin paletteSize) (x : Cut) :
    laneWord b.prefix (lane z x).val = laneWord (b.split (b.choose (lane z x).val)) x.val := by
  apply List.ext_getElem
  · simp [laneWord, b.prefix_length, hb.length_eq]
  · intro k hk hl
    have hh : k < (b.split (b.choose (lane z x).val)).length := by
      simpa only [laneWord, List.length_map] using hl
    simp only [laneWord, List.getElem_map, Bank.prefix, List.getElem_ofFn, select9_bit,
      broadcast_bit]
    change ((b.split (b.choose (lane z x).val))[k]?.getD 0).testBit x.val = _
    rw [List.getElem?_eq_getElem hh, Option.getD_some]

def Bank.selectedLabel (b : Bank) (side : Bool) (k : Fin 3) : Nat :=
  let w := secondPacketSize
  select9 (repeatBlock w (b.selector 0) 8) (repeatBlock w (b.selector 1) 8)
    (repeatBlock w (b.selector 2) 8) (repeatBlock w (b.selector 3) 8)
    (fun s => encodePlanes (n := 8) w fun i => broadcast (b.label s k (sideWire side i)))

theorem Bank.selectedLabel_lane (b : Bank) (side : Bool) (k : Fin 3)
    (z : Fin paletteSize) (x : Cut) (i : Fin 8) :
    readLane secondPacketSize (lane z x).val (b.selectedLabel side k) i =
      (b.label (b.choose (lane z x).val) k (sideWire side i)).testBit x.val := by
  have h := congrFun (readLane_encodePlanes (lane z x).isLt
    (fun i : Fin 8 => broadcast (b.label (b.choose (lane z x).val) k (sideWire side i)))) i
  simp only [Bank.selectedLabel, readLane, select9_bit, repeatBlock_testBit (lane z x).isLt,
    ite_eq_left i.isLt, Bank.choose]
  exact h.trans (broadcast_bit _ z x)

def sidePalette (side : Bool) (j z : Fin paletteSize) : Fin paletteSize :=
  if side then z else j

def palettePlane (side : Bool) (j : Fin paletteSize) (k : Fin 8) : Nat :=
  if side then
    (List.range paletteSize).foldr (fun t accum =>
      placeBlock coarseSecondSize t
        (if (paletteMask t).getLsbD k.val then 2 ^ coarseSecondSize - 1 else 0) ||| accum) 0
  else if (paletteMask j.val).getLsbD k.val then 2 ^ secondPacketSize - 1 else 0

theorem palettePlane_bit (side : Bool) (j z : Fin paletteSize) (x : Cut) (k : Fin 8) :
    (palettePlane side j k).testBit (lane z x).val =
      (paletteMask (sidePalette side j z).val).getLsbD k.val := by
  cases side
  · simp only [palettePlane, sidePalette, Bool.false_eq_true, ite_false]
    exact stripe_bit (lane z x).isLt ((paletteMask j.val).getLsbD k.val)
  · rw [palettePlane, ite_eq_left rfl, lane_val, Nat.mul_comm, Nat.add_comm, readStack]
    exact stripe_bit x.isLt _

def Bank.finisherInput (b : Bank) (side : Bool) (j : Fin paletteSize) : Nat :=
  select8Strict (b.selectedLabel side 0) (b.selectedLabel side 1) (b.selectedLabel side 2)
    (fun k => repeatBlock secondPacketSize (palettePlane side j k) 8)

theorem Bank.finisherInput_lane (b : Bank) (side : Bool) (j z : Fin paletteSize)
    (x : Cut) (i : Fin 8) :
    let tags := fun k : Fin 3 => (b.label (b.choose (lane z x).val) k (sideWire side i)).testBit x.val
    readLane secondPacketSize (lane z x).val (b.finisherInput side j) i =
      (paletteMask (sidePalette side j z).val).getLsbD (slot (tags 0) (tags 1) (tags 2)).val := by
  simp only [Bank.finisherInput, readLane, select8Strict_bit, repeatBlock_testBit (lane z x).isLt,
    ite_eq_left i.isLt, palettePlane_bit]
  simp only [← b.selectedLabel_lane, readLane]

end Rubik.Cube.Slotnet61.Lookahead.GroupedTail
