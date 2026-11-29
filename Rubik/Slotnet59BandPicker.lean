module

public import Rubik.Slotnet59PackedReplay
public import Rubik.Slotnet59SplitRank
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.Sort
import Mathlib.Order.Preorder.Finite

/-! The induced permutation on a row depends on the free-wire count in each
band. A verified lookup can share one diagram across all rows with that
signature. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open PackedChoose

theorem remainingWire_strictMono (a : BitVec 24) (ha : a.cpop.toNat = 8) :
    StrictMono (remainingWire a ha) := by
  have sorted : (List.finRange 24).Pairwise (· < ·) := List.pairwise_iff_getElem.mpr (by
    intro i j hi hj hij
    rw [List.getElem_finRange, List.getElem_finRange]
    exact hij)
  have h : (remainingWires a).Pairwise (· < ·) := sorted.filter _
  intro i j hij
  exact List.pairwise_iff_getElem.mp h i.val j.val
    ((remainingWires_length ha).symm ▸ i.isLt) ((remainingWires_length ha).symm ▸ j.isLt) hij

def forwardWire (stage : OneTurnStage) (choice : Bool) (a : BitVec 24)
    (ha : a.cpop.toNat = 8) (i : Fin 16) : Fin 16 :=
  remainingWireIndex (binaryOption stage choice a)
    ((binaryOption_cpop stage choice a).trans ha)
    (stage.wirePerm choice (remainingWire a ha i)) (by
      rw [binaryOption_bits, Equiv.symm_apply_apply]
      exact remainingWire_off a ha i)

theorem remainingWire_forward (stage : OneTurnStage) (choice : Bool) (a : BitVec 24)
    (ha : a.cpop.toNat = 8) (i : Fin 16) :
    remainingWire (binaryOption stage choice a) ((binaryOption_cpop stage choice a).trans ha)
      (forwardWire stage choice a ha i) = stage.wirePerm choice (remainingWire a ha i) := by
  apply remainingWire_index

theorem relativeWire_forward (stage : OneTurnStage) (choice : Bool) (a : BitVec 24)
    (ha : a.cpop.toNat = 8) (i : Fin 16) :
    relativeWire stage choice a ha (forwardWire stage choice a ha i) = i := by
  apply remainingWire_injective a ha
  simp only [relativeWire, remainingWire_index, remainingWire_forward, Equiv.symm_apply_apply]

theorem forwardWire_relative (stage : OneTurnStage) (choice : Bool) (a : BitVec 24)
    (ha : a.cpop.toNat = 8) (i : Fin 16) :
    forwardWire stage choice a ha (relativeWire stage choice a ha i) = i := by
  apply remainingWire_injective (binaryOption stage choice a) ((binaryOption_cpop stage choice a).trans ha)
  rw [remainingWire_forward, relativeWire, remainingWire_index, Equiv.apply_symm_apply]

/-- A wire permutation sends each consecutive band to one band, preserving
the order of wires within each band. -/
structure WireBands (p : Equiv.Perm (Fin 24)) where
  band : Fin 24 → Fin 24
  image : Fin 24 → Fin 24
  image_injective : Function.Injective image
  ordered : Monotone band
  mapsBand : ∀ w, band (p w) = image (band w)
  within : ∀ u v, band u = band v → (p u < p v ↔ u < v)

private theorem lt_iff_band_lt (band : Fin 24 → Fin 24) (ordered : Monotone band)
    (u v : Fin 24) (different : band u ≠ band v) : u < v ↔ band u < band v := by
  constructor
  · intro h
    exact lt_of_le_of_ne (ordered h.le) different
  · intro h
    exact lt_of_not_ge (fun reverse => h.not_ge (ordered reverse))

theorem WireBands.sameOrder {p : Equiv.Perm (Fin 24)} (layout : WireBands p)
    (a b c d : Fin 24) (ha : layout.band a = layout.band c) (hb : layout.band b = layout.band d)
    (ordered : a < b ↔ c < d) : p a < p b ↔ p c < p d := by
  by_cases same : layout.band a = layout.band b
  · rw [layout.within _ _ same, layout.within _ _ (ha.symm.trans (same.trans hb)), ordered]
  · have distinct₁ : layout.band (p a) ≠ layout.band (p b) := by
      intro eq
      apply same
      apply layout.image_injective
      simpa only [layout.mapsBand] using eq
    have distinct₂ : layout.band (p c) ≠ layout.band (p d) := by
      intro eq
      apply same
      apply layout.image_injective
      simpa only [layout.mapsBand, ← ha, ← hb] using eq
    rw [lt_iff_band_lt _ layout.ordered _ _ distinct₁, lt_iff_band_lt _ layout.ordered _ _ distinct₂,
      layout.mapsBand, layout.mapsBand, layout.mapsBand, layout.mapsBand, ha, hb]

def WireBands.key {p : Equiv.Perm (Fin 24)} (layout : WireBands p) (a : BitVec 24) :
    List (Fin 24) := (remainingWires a).map layout.band

theorem WireBands.band_eq_of_key {p : Equiv.Perm (Fin 24)} (layout : WireBands p)
    (a b : BitVec 24) (ha : a.cpop.toNat = 8) (hb : b.cpop.toNat = 8)
    (h : layout.key a = layout.key b) (i : Fin 16) :
    layout.band (remainingWire a ha i) = layout.band (remainingWire b hb i) := by
  have ha' : i.val < (remainingWires a).length := (remainingWires_length ha).symm ▸ i.isLt
  have hb' : i.val < (remainingWires b).length := (remainingWires_length hb).symm ▸ i.isLt
  change layout.band ((remainingWires a)[i.val]'ha') =
    layout.band ((remainingWires b)[i.val]'hb')
  have eq := congrArg (fun xs : List (Fin 24) => xs[i.val]?) h
  simpa only [WireBands.key, List.getElem?_map, List.getElem?_eq_getElem ha',
    List.getElem?_eq_getElem hb', Option.map_some, Option.some.injEq] using eq

theorem WireBands.sameRelativeWire (stage : OneTurnStage) (choice : Bool)
    (layout : WireBands (stage.wirePerm choice)) (a b : BitVec 24)
    (ha : a.cpop.toNat = 8) (hb : b.cpop.toNat = 8) (same : layout.key a = layout.key b) :
    relativeWire stage choice a ha = relativeWire stage choice b hb := by
  have order (i j : Fin 16) :
      forwardWire stage choice a ha i < forwardWire stage choice a ha j ↔
      forwardWire stage choice b hb i < forwardWire stage choice b hb j := by
    rw [← (remainingWire_strictMono (binaryOption stage choice a)
        ((binaryOption_cpop stage choice a).trans ha)).lt_iff_lt,
      ← (remainingWire_strictMono (binaryOption stage choice b)
        ((binaryOption_cpop stage choice b).trans hb)).lt_iff_lt]
    simp only [remainingWire_forward]
    exact layout.sameOrder _ _ _ _ (layout.band_eq_of_key a b ha hb same i)
      (layout.band_eq_of_key a b ha hb same j)
      ((remainingWire_strictMono a ha).lt_iff_lt.trans (remainingWire_strictMono b hb).lt_iff_lt.symm)
  let f (i : Fin 16) := forwardWire stage choice b hb (relativeWire stage choice a ha i)
  have hf : StrictMono f := by
    intro i j hij
    unfold f
    apply (order _ _).mp
    rwa [forwardWire_relative, forwardWire_relative]
  have e := hf.eq_id
  funext i
  have ef : f i = i := congrFun e i
  have he := congrArg (relativeWire stage choice b hb) ef
  simpa only [f, relativeWire_forward] using he

def bandIndex (packed : Nat) (wire : Fin 24) : Fin 24 :=
  Fin.ofNat 24 ((packed >>> (5 * wire.val)) % 32)

def bandDigits (labels : List (Fin 24)) : List Nat :=
  (List.finRange 24).map (fun label => labels.count label)

def bandScore (labels : List (Fin 24)) : Nat := Nat.ofDigits 32 (bandDigits labels)

private theorem zipWith_maps {α β γ δ : Type} (xs : List α)
    (f : α → β) (g : α → γ) (combine : β → γ → δ) :
    List.zipWith combine (xs.map f) (xs.map g) = xs.map (fun x => combine (f x) (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem bandScore_append (xs ys : List (Fin 24)) :
    bandScore (xs ++ ys) = bandScore xs + bandScore ys := by
  unfold bandScore
  rw [Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simp [bandDigits])]
  congr 1
  simp only [bandDigits, zipWith_maps, List.count_append]

theorem bandScore_flatMap {α : Type} (items : List α) (labels : α → List (Fin 24)) :
    bandScore (items.flatMap labels) = (items.map (fun x => bandScore (labels x))).sum := by
  induction items with
  | nil =>
    change bandScore [] = 0
    decide +kernel
  | cons x xs ih =>
    simp only [List.flatMap_cons, bandScore_append, List.map_cons, List.sum_cons, ih]

set_option maxHeartbeats 0 in
theorem bandScore_eq_of_sorted (xs ys : List (Fin 24)) (hx : xs.length ≤ 24)
    (hy : ys.length ≤ 24) (sx : List.Pairwise (· ≤ ·) xs) (sy : List.Pairwise (· ≤ ·) ys)
    (score : bandScore xs = bandScore ys) : xs = ys := by
  have small (labels : List (Fin 24)) (bound : labels.length ≤ 24) :
      ∀ n ∈ bandDigits labels, n < (32 : Nat) := by
    intro n member
    obtain ⟨label, _, rfl⟩ := List.mem_map.mp member
    exact (List.count_le_length ..).trans_lt (bound.trans_lt (by decide))
  have digits : bandDigits xs = bandDigits ys := Nat.ofDigits_inj_of_len_eq (by decide : 1 < (32 : Nat))
    (by simp [bandDigits]) (small xs hx) (small ys hy) score
  apply List.Perm.eq_of_pairwise' sx sy
  apply List.perm_iff_count.mpr
  intro label
  have h := congrArg (fun digits : List Nat => digits[label.val]?) digits
  simpa [bandDigits] using h

def nibbleWires (nibble : Fin 6) : List (Fin 24) :=
  (List.finRange 4).map fun offset => ⟨4 * nibble.val + offset.val, by omega⟩

theorem allNibbleWires : List.finRange 24 = (List.finRange 6).flatMap nibbleWires := by decide +kernel

def WireBands.nibbleKey {p : Equiv.Perm (Fin 24)} (layout : WireBands p)
    (nibble : Fin 6) (mask : BitVec 4) : List (Fin 24) :=
  ((List.finRange 4).filter fun offset => !mask.getLsbD offset.val).map
    fun offset => layout.band ⟨4 * nibble.val + offset.val, by omega⟩

theorem WireBands.key_nibbles {p : Equiv.Perm (Fin 24)} (layout : WireBands p)
    (a : BitVec 24) :
    layout.key a = (List.finRange 6).flatMap
      (fun nibble => layout.nibbleKey nibble (a.extractLsb' (4 * nibble.val) 4)) := by
  rw [WireBands.key, remainingWires, allNibbleWires, List.filter_flatMap, List.map_flatMap]
  congr 1
  funext nibble
  simp only [nibbleWires, List.filter_map, List.map_map, Function.comp_def, WireBands.nibbleKey]
  simp only [BitVec.getLsbD_extractLsb', Fin.isLt, decide_true, Bool.true_and, Nat.add_comm]

structure PackedBands {p : Equiv.Perm (Fin 24)} (layout : WireBands p) where
  table : Fin 6 → Nat
  checked : ∀ nibble (mask : BitVec 4),
    rankLookup (table nibble) 120 mask.toNat = bandScore (layout.nibbleKey nibble mask)

def PackedBands.key {p : Equiv.Perm (Fin 24)} {layout : WireBands p}
    (tables : PackedBands layout) (a : BitVec 24) : Nat :=
  ((List.finRange 6).map fun nibble =>
    rankLookup (tables.table nibble) 120 (a.extractLsb' (4 * nibble.val) 4).toNat).sum

theorem PackedBands.key_eq {p : Equiv.Perm (Fin 24)} {layout : WireBands p}
    (tables : PackedBands layout) (a : BitVec 24) : tables.key a = bandScore (layout.key a) := by
  simp only [PackedBands.key, tables.checked]
  rw [layout.key_nibbles, bandScore_flatMap]

theorem WireBands.key_sorted {p : Equiv.Perm (Fin 24)} (layout : WireBands p) (a : BitVec 24) :
    (layout.key a).Pairwise (· ≤ ·) := by
  have sorted : (List.finRange 24).Pairwise (· < ·) := List.pairwise_iff_getElem.mpr (by
    intro i j hi hj hij
    rw [List.getElem_finRange, List.getElem_finRange]
    exact hij)
  rw [WireBands.key, List.pairwise_map]
  exact (sorted.filter _).imp (fun h => layout.ordered h.le)

theorem PackedBands.sameKey {p : Equiv.Perm (Fin 24)} {layout : WireBands p}
    (tables : PackedBands layout) (a b : BitVec 24) (ha : a.cpop.toNat = 8)
    (hb : b.cpop.toNat = 8) (same : tables.key a = tables.key b) : layout.key a = layout.key b := by
  rw [tables.key_eq, tables.key_eq] at same
  apply bandScore_eq_of_sorted _ _ _ _ (layout.key_sorted a) (layout.key_sorted b) same
  · simp [WireBands.key, remainingWires_length ha]
  · simp [WireBands.key, remainingWires_length hb]

open PackedChoose

structure NumericBandEntry (stage : OneTurnStage) (choice : Bool)
    {layout : WireBands (stage.wirePerm choice)} (tables : PackedBands layout) where
  key : Nat
  representative : BitVec 24
  weight : representative.cpop.toNat = 8
  represents : tables.key representative = key
  diagram : VerifiedShuffle
  sameWires : (List.finRange 16).map diagram.wire = relativeWireKey stage choice representative

structure NumericBandChoice (stage : OneTurnStage) (choice : Bool) where
  layout : WireBands (stage.wirePerm choice)
  tables : PackedBands layout
  lookup : Nat → Option (NumericBandEntry stage choice tables)

def NumericBandChoice.pick {stage : OneTurnStage} {choice : Bool}
    (rules : NumericBandChoice stage choice) (a : BitVec 24) : Option (List PackedBitPerm.Layer) :=
  let key := rules.tables.key a
  match rules.lookup key with
  | none => none
  | some entry => if entry.key == key then some entry.diagram.layers else none

theorem NumericBandChoice.pick_sound {stage : OneTurnStage} {choice : Bool}
    (rules : NumericBandChoice stage choice) (a : BitVec 24) (ha : a.cpop.toNat = 8)
    (layers : List PackedBitPerm.Layer) (known : rules.pick a = some layers) :
    checkRewire 16 8 layers (relativeWire stage choice a ha) = true := by
  dsimp only [pick] at known
  split at known
  · contradiction
  · rename_i entry _
    split at known
    · rename_i hkey
      have key : rules.tables.key a = rules.tables.key entry.representative :=
        (beq_iff_eq.mp hkey).symm.trans entry.represents.symm
      have same := rules.tables.sameKey a entry.representative ha entry.weight key
      have eq := rules.layout.sameRelativeWire stage choice a entry.representative ha entry.weight same
      have wires := entry.sameWires
      rw [relativeWireKey_eq _ _ _ entry.weight, ← List.ofFn_eq_map, ← List.ofFn_eq_map] at wires
      rw [← Option.some.inj known, eq, ← List.ofFn_injective wires]
      exact entry.diagram.checked
    · contradiction

private theorem relativeWire_eq_of_swaps (s t : OneTurnStage) (choice : Bool)
    (swaps : optionSwaps s choice = optionSwaps t choice) (a : BitVec 24) (ha : a.cpop.toNat = 8) :
    relativeWire s choice a ha = relativeWire t choice a ha := by
  have wire : s.wirePerm choice = t.wirePerm choice := congrArg Network.wirePermutation swaps
  have binary : binaryOption s choice = binaryOption t choice := congrArg (eval Network.bitSwap) swaps
  unfold relativeWire
  simp only [wire, binary]

def numericBandPicker (stage : OneTurnStage) (rules : (choice : Bool) → NumericBandChoice stage choice) :
    SwitchPicker where
  pick := fun t choice a =>
    if optionSwaps t choice == optionSwaps stage choice then (rules choice).pick a else none
  sound := by
    intro t choice a b ha hb hab layers h bits
    split at h
    · rename_i same
      apply checked_row_pullback t choice a b ha hb hab layers _ bits
      rw [relativeWire_eq_of_swaps t stage choice (beq_iff_eq.mp same) a ha]
      exact (rules choice).pick_sound a ha layers h
    · contradiction

end Rubik.Cube.Slotnet59
