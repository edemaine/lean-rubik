module

public import Rubik.OddHTMPairedLayer
public import Rubik.OddHTMPackedWindow
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic

/-! Convert a paired layer to the row layout used by existing
certificates. The product of the corner and up/down edge signs selects
the twelve middle-edge lanes for each legacy row. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap

open PairedPhaseTwo

def even {n : Nat} (p : Equiv.Perm (Fin n)) : Bool := Equiv.Perm.sign p == 1

private theorem even_product (a b : ℤˣ) : ((a * b) == 1) = ((a == 1) == (b == 1)) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> decide

theorem middle_even (p : preservedPhase) :
    even (middle p) = (even (corners p) == even (edges p)) := by
  have h : Equiv.Perm.sign (corners p) * Equiv.Perm.sign (edges p) * Equiv.Perm.sign (middle p) = 1 :=
    parity_eq_one p
  have hm := eq_inv_of_mul_eq_one_right h
  rw [Int.units_inv_eq_self] at hm
  unfold even
  rw [hm, even_product]

def projectMiddle (lane : Fin 24) : Fin 12 :=
  middleIndex ((Fin.castLEEmb (show 2 ≤ 4 by decide)).trans
    ((permIndex 4).symm lane).toEmbedding)

def restoreMiddle (isEven : Bool) (i : Fin 12) : Fin 24 :=
  ((List.finRange 24).find? (fun lane =>
    projectMiddle lane == i && even ((permIndex 4).symm lane) == isEven)).getD 0

private def restoreMiddleCheck : Bool :=
  (List.finRange 24).all fun lane =>
    restoreMiddle (even ((permIndex 4).symm lane)) (projectMiddle lane) == lane

set_option maxRecDepth 8192 in
private theorem restoreMiddleCheck_true : restoreMiddleCheck = true := by
  decide +native

theorem restoreMiddle_project (lane : Fin 24) :
    restoreMiddle (even ((permIndex 4).symm lane)) (projectMiddle lane) = lane :=
  beq_iff_eq.mp (List.all_eq_true.mp restoreMiddleCheck_true lane (List.mem_finRange lane))

private theorem middle_witness_index (i : Fin 2) :
    phaseMiddleIndex (middleWitness i) = Fin.castLE (show 2 ≤ 4 by decide) i := by
  let r : Fin (markedStickers 2 .x).length := ⟨i.val, by rw [marked_sizes.2.2]; have := i.isLt; omega⟩
  have h : middleWitness i = phaseMarkNodup.2.2.getEquiv _ r := by
    rfl
  rw [h]
  simp only [phaseMiddleIndex, Equiv.trans_apply, Equiv.symm_apply_apply, finCongr]
  rfl

theorem projectMiddle_coords (p : preservedPhase) :
    projectMiddle (PairedPhaseTwo.coords p).2.2 = (CosetBitmap.rowCoords p).2.2 := by
  change middleIndex ((Fin.castLEEmb _).trans
    ((permIndex 4).symm ((permIndex 4) (middle p))).toEmbedding) =
    middleIndex ((Equiv.embeddingCongr (.refl _) phaseMiddleIndex) (middleImages p))
  rw [Equiv.symm_apply_apply]
  apply congrArg middleIndex
  apply Function.Embedding.ext
  intro i
  change phaseMiddleIndex (markedPermutation p 2 .x
      (phaseMiddleIndex.symm (Fin.castLE (by decide : 2 ≤ 4) i))) =
    phaseMiddleIndex (markedPermutation p 2 .x (middleWitness i))
  rw [← middle_witness_index, Equiv.symm_apply_apply]

def rankEven : Vector Bool 40320 :=
  Vector.ofFn fun i => even ((permIndex 8).symm i)

private theorem rankEven_perm (p : Equiv.Perm (Fin 8)) :
    rankEven[((permIndex 8) p).val]'((permIndex 8) p).isLt = even p := by
  simp only [rankEven, Vector.getElem_ofFn]
  change even ((permIndex 8).symm ((permIndex 8) p)) = even p
  rw [Equiv.symm_apply_apply]

def conversionMask (isEven : Bool) : MaskPull :=
  maskPull fun j => restoreMiddle isEven (Fin.ofNat 12 j.val)

def evenMask : MaskPull := conversionMask true
def oddMask : MaskPull := conversionMask false

@[inline] def legacyRow (bytes : @& ByteArray) (c e : Fin 40320) : UInt16 :=
  let pair : Fin 20160 := ⟨e.val / 2, by have := e.isLt; omega⟩
  let table := if rankEven[c.val] == rankEven[e.val] then evenMask else oddMask
  (table.apply (readRow bytes (rowIndex c pair))).toUInt16 &&& 4095

theorem legacyRow_bit (bytes : ByteArray) (c e : Fin 40320) (m : Fin 12) :
    (legacyRow bytes c e).toNat.testBit m.val =
      rowMarked bytes (c, ⟨e.val / 2, by have := e.isLt; omega⟩,
        restoreMiddle (rankEven[c.val] == rankEven[e.val]) m) := by
  have htable (b : Bool) : (if b then evenMask else oddMask) = conversionMask b := by
    cases b <;> rfl
  have hm : Fin.ofNat 12 m.val = m := Fin.ext (Nat.mod_eq_of_lt m.isLt)
  let lane : Fin 24 := ⟨m.val, m.isLt.trans (by decide)⟩
  simp only [legacyRow, htable, conversionMask, rowMarked, UInt16.toNat_and,
    UInt32.toNat_toUInt16, Nat.testBit_and, Nat.testBit_mod_two_pow,
    show (4095 : UInt16).toNat = 2 ^ 12 - 1 by decide, Nat.testBit_two_pow_sub_one,
    decide_eq_true m.isLt, decide_eq_true (m.isLt.trans (by decide : 12 < 16)),
    Bool.true_and, Bool.and_true]
  rw [maskPull_bit _ _ lane]
  simp only [lane, hm]

theorem legacyRow_coords (bytes : ByteArray) (p : preservedPhase) :
    let q := CosetBitmap.rowCoords p
    (legacyRow bytes q.1 q.2.1).toNat.testBit q.2.2.val =
      rowMarked bytes (PairedPhaseTwo.coords p) := by
  dsimp only
  rw [legacyRow_bit]
  have hc : rankEven[(CosetBitmap.rowCoords p).1.val] = even (corners p) := rankEven_perm _
  have he : rankEven[(CosetBitmap.rowCoords p).2.1.val] = even (edges p) := rankEven_perm _
  rw [hc, he, ← middle_even, ← projectMiddle_coords]
  let lane := (PairedPhaseTwo.coords p).2.2
  have hs : even ((permIndex 4).symm lane) = even (middle p) := by
    change even ((permIndex 4).symm ((permIndex 4) (middle p))) = even (middle p)
    rw [Equiv.symm_apply_apply]
  have hm : restoreMiddle (even (middle p)) (projectMiddle lane) = lane :=
    hs ▸ restoreMiddle_project lane
  rw [hm]
  rfl

def toLegacy (bytes : @& ByteArray) : ByteArray :=
  CosetBitmap.appendRows CosetBitmap.rowCount
    (fun r => legacyRow bytes (Fin.ofNat 40320 (r.val / 40320)) (Fin.ofNat 40320 r.val))
    (ByteArray.emptyWithCapacity (2 * CosetBitmap.rowCount))

theorem readRow_toLegacy (bytes : ByteArray) (c e : Fin 40320) :
    CosetBitmap.readRow (toLegacy bytes) (CosetBitmap.rowIndex c.val e.val) = legacyRow bytes c e := by
  let r : Fin CosetBitmap.rowCount := ⟨_, CosetBitmap.rowIndex_lt c e⟩
  let f (i : Fin CosetBitmap.rowCount) :=
    legacyRow bytes (Fin.ofNat 40320 (i.val / 40320)) (Fin.ofNat 40320 i.val)
  have h := (CosetBitmap.appendRows_spec f 0
    (ByteArray.emptyWithCapacity (2 * CosetBitmap.rowCount)) rfl).2.2 r
  rw [Nat.zero_add] at h
  change CosetBitmap.readRow (toLegacy bytes) (CosetBitmap.rowIndex c.val e.val) = f r at h
  rw [h]
  have he := e.isLt
  have hc' : Fin.ofNat 40320 (r.val / 40320) = c := by
    apply Fin.ext
    rw [Fin.val_ofNat, show r.val / 40320 = c.val by dsimp [r, CosetBitmap.rowIndex]; omega]
    exact Nat.mod_eq_of_lt c.isLt
  have he' : Fin.ofNat 40320 r.val = e := by
    apply Fin.ext
    rw [Fin.val_ofNat]
    dsimp [r, CosetBitmap.rowIndex]
    omega
  simp only [f, hc', he']

theorem toLegacy_marked (bytes : ByteArray) (p : preservedPhase) :
    CosetBitmap.rowMarked (toLegacy bytes) (CosetBitmap.rowCoords p) =
      rowMarked bytes (PairedPhaseTwo.coords p) := by
  rw [CosetBitmap.rowMarked, readRow_toLegacy]
  exact legacyRow_coords bytes p

theorem toLegacy_sound {p : PositionPerm} {k : Nat} {bytes : ByteArray} (h : Sound p k bytes) :
    CosetBitmap.RowSound p k (toLegacy bytes) := by
  intro g hg
  exact h g ((toLegacy_marked bytes g) ▸ hg)

def windowState (budget start : Nat) (n : Nat) : ByteArray × PackedLayerWindow :=
  let bytes := layer start
  n.fold (fun _ _ prior =>
    let bytes := gatherRows phaseTwoRowPulls prior.1
    let out := prior.2
    let radius := out.main.radius + 1
    (bytes, ⟨⟨budget - radius, radius, toLegacy bytes⟩, out.layers⟩))
    (bytes, ⟨⟨budget - start, start, toLegacy bytes⟩, []⟩)

/-- Build consecutive paired layers and translate each once for the certificate checker. -/
def window (budget start n : Nat) : PackedLayerWindow := (windowState budget start n).2

private theorem windowState_spec {budget start n : Nat} (h : start + n ≤ budget) :
    let state := windowState budget start n
    let out := state.2
    Sound 1 out.main.radius state.1 ∧ out.main.radius = start + n ∧
      out.main.entryDepth + out.main.radius = budget ∧ ∀ l ∈ out.layers, l.valid budget := by
  induction n with
  | zero =>
    simp only [windowState, Nat.fold_zero, Nat.add_zero, PackedLayerWindow.layers, List.mem_singleton]
    have hb : budget - start + start = budget := Nat.sub_add_cancel (by omega)
    exact ⟨layer_sound start, trivial, hb, fun l he => he.symm ▸ ⟨toLegacy_sound (layer_sound start), hb.le⟩⟩
  | succ n ih =>
    let prior := windowState budget start n
    obtain ⟨hm, hr, _, hv⟩ := ih (by omega)
    change Sound 1 prior.2.main.radius prior.1 at hm
    change prior.2.main.radius = start + n at hr
    let radius := prior.2.main.radius + 1
    let bytes := gatherRows phaseTwoRowPulls prior.1
    have hp : Sound 1 radius bytes := gatherRows_sound hm
    have hb : budget - radius + radius = budget := Nat.sub_add_cancel (by dsimp [radius]; omega)
    simp only [windowState, Nat.fold_succ]
    change Sound 1 radius bytes ∧ radius = start + (n + 1) ∧
      budget - radius + radius = budget ∧
      ∀ l ∈ (⟨budget - radius, radius, toLegacy bytes⟩ : PackedEntryLayer) :: prior.2.layers,
        l.valid budget
    refine ⟨hp, by simp only [radius, hr, Nat.add_assoc], hb, ?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with he | he
    · exact he.symm ▸ ⟨toLegacy_sound hp, hb.le⟩
    · exact hv l he

theorem window_spec {budget start n : Nat} (h : start + n ≤ budget) :
    let out := window budget start n
    out.main.radius = start + n ∧ out.main.entryDepth + out.main.radius = budget ∧
      ∀ l ∈ out.layers, l.valid budget := by
  unfold window
  exact (windowState_spec h).2

end Rubik.Cube.Odd.HTM.PairedBitmap
