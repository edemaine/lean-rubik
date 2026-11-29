module

public import Rubik.Slotnet59Prefix
public import Rubik.PackedChoosePlane
import Mathlib.Tactic

/-! A row fixes the first eight selected wires. The second mask is indexed
only on the sixteen remaining wires, in their original order. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open Network PackedChoose

def marked {n : Nat} (x : BitVec n) : Finset (Fin n) :=
  Finset.univ.filter fun w => x.getLsbD w.val = true

private theorem pack_bits {n : Nat} (x : BitVec n) :
    pack (fun i => x.getLsbD i.val) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact getLsbD_pack _ (⟨i, hi⟩ : Fin n)

theorem marked_card {n : Nat} (x : BitVec n) : (marked x).card = x.cpop.toNat := by
  calc
    _ = (pack (fun j => x.getLsbD j.val)).cpop.toNat := (cpop_pack _).symm
    _ = _ := by rw [pack_bits]

def remainingWires (a : BitVec 24) : List (Fin 24) :=
  (List.finRange 24).filter fun w => !a.getLsbD w.val

theorem mem_remaining {a : BitVec 24} (w : Fin 24) :
    w ∈ remainingWires a ↔ a.getLsbD w.val = false := by
  simp [remainingWires]

theorem remainingWires_length {a : BitVec 24} (ha : a.cpop.toNat = 8) :
    (remainingWires a).length = 16 := by
  have h : (remainingWires a).toFinset = (marked a)ᶜ := by
    ext w
    rw [List.mem_toFinset, mem_remaining]
    simp only [marked, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    cases a.getLsbD w.val <;> decide
  have hn : (remainingWires a).Nodup := (List.nodup_finRange 24).filter _
  rw [← List.toFinset_card_of_nodup hn, h, Finset.card_compl, marked_card, ha,
    Fintype.card_fin]

def remainingWire (a : BitVec 24) (ha : a.cpop.toNat = 8) (i : Fin 16) : Fin 24 :=
  (remainingWires a).get (i.cast (remainingWires_length ha).symm)

theorem remainingWire_off (a : BitVec 24) (ha : a.cpop.toNat = 8) (j : Fin 16) :
    a.getLsbD (remainingWire a ha j).val = false :=
  (mem_remaining _).mp (List.get_mem _ _)

theorem remainingWire_injective (a : BitVec 24) (ha : a.cpop.toNat = 8) :
    Function.Injective (remainingWire a ha) := by
  intro i j h
  apply Fin.ext
  have hn : (remainingWires a).Nodup := (List.nodup_finRange 24).filter _
  have he := hn.injective_get (show (remainingWires a).get _ = (remainingWires a).get _ from h)
  exact congrArg (fun t : Fin (remainingWires a).length => t.val) he

theorem exists_remainingWire (a : BitVec 24) (ha : a.cpop.toNat = 8)
    (w : Fin 24) (hw : a.getLsbD w.val = false) : ∃ j, remainingWire a ha j = w := by
  have hm := (mem_remaining w).mpr hw
  obtain ⟨j, hj⟩ := (List.mem_iff_get.mp hm)
  exact ⟨j.cast (remainingWires_length ha), hj⟩

def compactMask (a : BitVec 24) (ha : a.cpop.toNat = 8) (b : BitVec 24) : BitVec 16 :=
  pack fun i => b.getLsbD (remainingWire a ha i).val

private theorem bit_off_of_disjoint (a b : BitVec 24) (disjoint : a &&& b = 0)
    (w : Fin 24) (hw : b.getLsbD w.val = true) : a.getLsbD w.val = false := by
  have he := congrArg (fun x : BitVec 24 => x.getLsbD w.val) disjoint
  rw [BitVec.getLsbD_and, hw, Bool.and_true] at he
  simpa using he

theorem compactMask_cpop (a : BitVec 24) (ha : a.cpop.toNat = 8) (b : BitVec 24)
    (disjoint : a &&& b = 0) : (compactMask a ha b).cpop.toNat = b.cpop.toNat := by
  have h : (marked (compactMask a ha b)).map ⟨remainingWire a ha, remainingWire_injective a ha⟩ =
      marked b := by
    ext w
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, marked,
      Finset.mem_filter, Finset.mem_univ, true_and, compactMask, getLsbD_pack]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hw
      obtain ⟨j, rfl⟩ := exists_remainingWire a ha w (bit_off_of_disjoint a b disjoint w hw)
      exact ⟨j, hw, rfl⟩
  rw [← marked_card (compactMask a ha b), ← marked_card b, ← h, Finset.card_map]

theorem compactMask_injective (a : BitVec 24) (ha : a.cpop.toNat = 8)
    (b c : BitVec 24) (hb : a &&& b = 0) (hc : a &&& c = 0)
    (h : compactMask a ha b = compactMask a ha c) : b = c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let w : Fin 24 := ⟨i, hi⟩
  by_cases hw : a.getLsbD w.val = false
  · obtain ⟨j, hj⟩ := exists_remainingWire a ha w hw
    have he := congrArg (fun v : BitVec 16 => v.getLsbD j.val) h
    simpa only [compactMask, getLsbD_pack, hj] using he
  · have hboff : b.getLsbD w.val = false :=
      Bool.eq_false_of_not_eq_true (fun he => hw (bit_off_of_disjoint a b hb w he))
    have hcoff : c.getLsbD w.val = false :=
      Bool.eq_false_of_not_eq_true (fun he => hw (bit_off_of_disjoint a c hc w he))
    exact hboff.trans hcoff.symm

theorem binaryOption_bits (t : OneTurnStage) (choice : Bool) (a : BitVec 24) (w : Fin 24) :
    (binaryOption t choice a).getLsbD w.val =
      a.getLsbD ((t.wirePerm choice).symm w).val := by
  let labels (j : Fin 24) := a.getLsbD j.val
  have h := packing_commutes id (optionSwaps t choice) labels
  change pack (colorOption t choice labels) = binaryOption t choice (pack labels) at h
  rw [colorOption_action, pack_bits] at h
  rw [← h, getLsbD_pack]
  rfl

theorem binaryOption_cpop (t : OneTurnStage) (choice : Bool) (a : BitVec 24) :
    (binaryOption t choice a).cpop.toNat = a.cpop.toNat := by
  let labels (j : Fin 24) := a.getLsbD j.val
  let after (j : Fin 24) := (binaryOption t choice a).getLsbD j.val
  have he : after = permute (t.wirePerm choice) labels := by
    funext j
    exact binaryOption_bits t choice a j
  have h := balanced_permute labels labels (fun _ => rfl) (t.wirePerm choice) true
  rw [← he] at h
  calc
    _ = (pack after).cpop.toNat := by rw [pack_bits]
    _ = (pack labels).cpop.toNat := by rw [cpop_pack, cpop_pack]; exact h
    _ = _ := by rw [pack_bits]

theorem binaryOption_disjoint (t : OneTurnStage) (choice : Bool) (a b : BitVec 24)
    (h : a &&& b = 0) : binaryOption t choice a &&& binaryOption t choice b = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let w : Fin 24 := ⟨i, hi⟩
  rw [BitVec.getLsbD_and, binaryOption_bits t choice a w, binaryOption_bits t choice b w]
  rw [← BitVec.getLsbD_and, h]
  simp

def remainingWireIndex (a : BitVec 24) (ha : a.cpop.toNat = 8) (w : Fin 24)
    (hw : a.getLsbD w.val = false) : Fin 16 :=
  ⟨(remainingWires a).idxOf w,
    (remainingWires_length ha) ▸ List.idxOf_lt_length_of_mem ((mem_remaining w).mpr hw)⟩

theorem remainingWire_index (a : BitVec 24) (ha : a.cpop.toNat = 8) (w : Fin 24)
    (hw : a.getLsbD w.val = false) :
    remainingWire a ha (remainingWireIndex a ha w hw) = w := by
  unfold remainingWire
  exact List.getElem_idxOf _

/-- The induced source wire on the compact sixteen-bit row. -/
def relativeWire (t : OneTurnStage) (choice : Bool) (a : BitVec 24)
    (ha : a.cpop.toNat = 8) (i : Fin 16) : Fin 16 :=
  let a' := binaryOption t choice a
  let ha' := (binaryOption_cpop t choice a).trans ha
  let w := remainingWire a' ha' i
  remainingWireIndex a ha ((t.wirePerm choice).symm w) (by
    rw [← binaryOption_bits]
    exact remainingWire_off a' ha' i)

theorem compactMask_after (t : OneTurnStage) (choice : Bool) (a b : BitVec 24)
    (ha : a.cpop.toNat = 8) (i : Fin 16) :
    let a' := binaryOption t choice a
    let ha' := (binaryOption_cpop t choice a).trans ha
    (compactMask a' ha' (binaryOption t choice b)).getLsbD i.val =
      (compactMask a ha b).getLsbD (relativeWire t choice a ha i).val := by
  dsimp only
  rw [compactMask, getLsbD_pack, binaryOption_bits, compactMask, getLsbD_pack,
    relativeWire, remainingWire_index]

/-- The bitmap column of a compact second mask. -/
def columnOrdinal (a : BitVec 24) (ha : a.cpop.toNat = 8) (b : BitVec 24) : Nat :=
  rankBits 16 8 (compactMask a ha b)

/-- Pull back one complete row with the checked switch network. -/
theorem checked_row_pullback
    (t : OneTurnStage) (choice : Bool) (a b : BitVec 24)
    (ha : a.cpop.toNat = 8) (hb : b.cpop.toNat = 8) (hab : a &&& b = 0)
    (layers : List PackedBitPerm.Layer)
    (checked : checkRewire 16 8 layers (relativeWire t choice a ha) = true) (bitmap : Nat) :
    let a' := binaryOption t choice a
    let b' := binaryOption t choice b
    let ha' := (binaryOption_cpop t choice a).trans ha
    (PackedBitPerm.apply layers bitmap).testBit (columnOrdinal a ha b) =
      bitmap.testBit (columnOrdinal a' ha' b') := by
  let a' := binaryOption t choice a
  let b' := binaryOption t choice b
  have ha' := (binaryOption_cpop t choice a).trans ha
  have hb' := (binaryOption_cpop t choice b).trans hb
  have hab' := binaryOption_disjoint t choice a b hab
  have hex (bits : BitVec 16) (h : bits.cpop.toNat = 8) : ∃ m : Mask 16 8, m.asBitVec = bits := by
    obtain ⟨m, hm⟩ := Mask.exists_asBitVec bits
    refine ⟨h ▸ m, ?_⟩
    generalize bits.cpop.toNat = k at h m
    cases h
    exact hm
  obtain ⟨m, hm⟩ := hex (compactMask a ha b) ((compactMask_cpop a ha b hab).trans hb)
  obtain ⟨out, hout⟩ := hex (compactMask a' ha' b') ((compactMask_cpop a' ha' b' hab').trans hb')
  have he := checkRewire_sound layers (relativeWire t choice a ha) checked m out
    (fun i => by rw [hm, hout]; exact compactMask_after t choice a b ha i) bitmap
  change (PackedBitPerm.apply layers bitmap).testBit (columnOrdinal a ha b) =
    bitmap.testBit (columnOrdinal a' ha' b')
  unfold columnOrdinal
  rw [← hm, ← hout, rankBits_asBitVec, rankBits_asBitVec]
  exact he

end Rubik.Cube.Slotnet59
