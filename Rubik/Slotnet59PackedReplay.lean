module

public import Rubik.Slotnet59RowSet
import Mathlib.Tactic

/-! Backward reachability on an array of packed fixed-weight rows. The
permutation certificates are independent of the contents of the rows. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open PackedChoose PackedBitPerm TwoOptionNetwork

theorem rowCount_eq : rowCount = (24 : Nat).choose 8 := by
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

def rowOrdinal (a : BitVec 24) : Nat := rankBits 24 8 a

theorem rowOrdinal_lt (a : BitVec 24) (ha : a.cpop.toNat = 8) :
    rowOrdinal a < rowCount :=
  rowCount_eq.symm ▸ rankBits_lt a ha

theorem rowOrdinal_injective (a a' : BitVec 24)
    (ha : a.cpop.toNat = 8) (ha' : a'.cpop.toNat = 8)
    (h : rowOrdinal a = rowOrdinal a') : a = a' := by
  have he := congrArg (unrankBits 24 8) h
  rwa [rowOrdinal, rowOrdinal, unrankBits_rankBits a ha, unrankBits_rankBits a' ha'] at he

theorem columnOrdinal_injective (a b b' : BitVec 24) (ha : a.cpop.toNat = 8)
    (hb : b.cpop.toNat = 8) (hb' : b'.cpop.toNat = 8)
    (hab : a &&& b = 0) (hab' : a &&& b' = 0)
    (h : columnOrdinal a ha b = columnOrdinal a ha b') : b = b' := by
  apply compactMask_injective a ha b b' hab hab'
  have he := congrArg (unrankBits 16 8) h
  rwa [columnOrdinal, columnOrdinal,
    unrankBits_rankBits _ ((compactMask_cpop a ha b hab).trans hb),
    unrankBits_rankBits _ ((compactMask_cpop a ha b' hab').trans hb')] at he

def readRow (rows : RowSet) (a : BitVec 24) : Nat :=
  getRow rows (rowOrdinal a)

def readCell (rows : RowSet) (a b : BitVec 24) (ha : a.cpop.toNat = 8) : Bool :=
  (readRow rows a).testBit (columnOrdinal a ha b)

/-- Every set bit records an input routed to the target by these stages. -/
def BitmapSound (rows : BitVec 24 → Nat) (stages : List OneTurnStage) : Prop :=
  ∀ (a b : BitVec 24) (ha : a.cpop.toNat = 8), b.cpop.toNat = 8 → a &&& b = 0 →
    (rows a).testBit (columnOrdinal a ha b) = true →
      Routes (stages.map ternaryOption) (a, b) groupTarget

/-- A missing switch network contributes no reachable states. Supplied
networks must match the compact permutation of their row. -/
structure SwitchPicker where
  pick : OneTurnStage → Bool → BitVec 24 → Option (List Layer)
  sound : ∀ t choice a b (ha : a.cpop.toNat = 8) (_hb : b.cpop.toNat = 8) (_hab : a &&& b = 0)
      layers, pick t choice a = some layers → ∀ bitmap : Nat,
    (PackedBitPerm.apply layers bitmap).testBit (columnOrdinal a ha b) =
      bitmap.testBit (columnOrdinal (binaryOption t choice a)
        ((binaryOption_cpop t choice a).trans ha) (binaryOption t choice b))

/-- A checked diagram can be stored once and reused wherever its relative
wire permutation occurs. -/
structure VerifiedShuffle where
  wire : Fin 16 → Fin 16
  layers : List Layer
  checked : checkRewire 16 8 layers wire = true

/-- Store each free wire’s compact index in a four-bit field. -/
def positionTable (offset : Nat) : List (Fin 24) → Nat
  | [] => 0
  | w :: tail => (offset <<< (4 * w.val)) ||| positionTable (offset + 1) tail

private theorem testBit_positionWord (offset : Nat) (h : offset < 16)
    (u w : Fin 24) (j : Nat) (hj : j < 4) :
    (offset <<< (4 * u.val)).testBit (4 * w.val + j) =
      if u = w then offset.testBit j else false := by
  rw [Nat.testBit_shiftLeft]
  by_cases e : u = w
  · subst u
    simp
  · rw [ite_eq_right e]
    by_cases low : 4 * u.val ≤ 4 * w.val + j
    · have hv : u.val ≠ w.val := fun h => e (Fin.ext h)
      have gap : 4 ≤ 4 * w.val + j - 4 * u.val := by omega
      have hp : 16 ≤ 2 ^ (4 * w.val + j - 4 * u.val) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) gap
      simp only [low, decide_true, Bool.true_and]
      exact Nat.testBit_lt_two_pow (h.trans_le hp)
    · simp [low]

private theorem testBit_positionTable_off (ls : List (Fin 24)) (offset : Nat)
    (bound : offset + ls.length ≤ 16) (w : Fin 24) (off : w ∉ ls) (j : Nat) (hj : j < 4) :
    (positionTable offset ls).testBit (4 * w.val + j) = false := by
  induction ls generalizing offset with
  | nil => simp [positionTable]
  | cons u tail ih =>
    simp only [List.length_cons] at bound
    have hu : u ≠ w := fun e => off (e ▸ List.mem_cons_self)
    rw [positionTable, Nat.testBit_or, testBit_positionWord offset (by omega) u w j hj, ite_eq_right hu]
    exact ih (offset + 1) (by omega) (fun h => off (List.mem_cons_of_mem _ h))

private theorem testBit_positionTable (ls : List (Fin 24)) (nodup : ls.Nodup)
    (offset : Nat) (bound : offset + ls.length ≤ 16) (w : Fin 24) (on : w ∈ ls)
    (j : Nat) (hj : j < 4) :
    (positionTable offset ls).testBit (4 * w.val + j) = (offset + ls.idxOf w).testBit j := by
  induction ls generalizing offset with
  | nil => simp at on
  | cons u tail ih =>
    simp only [List.length_cons] at bound
    obtain ⟨notTail, tailNodup⟩ := List.nodup_cons.mp nodup
    rw [positionTable, Nat.testBit_or, testBit_positionWord offset (by omega) u w j hj]
    by_cases e : u = w
    · subst u
      rw [ite_eq_left rfl, List.idxOf_cons_self, Nat.add_zero,
        testBit_positionTable_off tail (offset + 1) (by omega) w notTail j hj]
      simp
    · rw [ite_eq_right e, Bool.false_or, List.idxOf_cons_ne _ e]
      rw [show offset + (tail.idxOf w).succ = offset + 1 + tail.idxOf w by omega]
      exact ih tailNodup (offset + 1) (by omega) ((List.mem_cons.mp on).resolve_left (Ne.symm e))

def positionIndex (table : Nat) (w : Fin 24) : Fin 16 :=
  Fin.ofNat 16 (table >>> (4 * w.val))

private theorem positionIndex_eq (ls : List (Fin 24)) (nodup : ls.Nodup)
    (bound : ls.length ≤ 16) (w : Fin 24) (on : w ∈ ls) :
    positionIndex (positionTable 0 ls) w = Fin.ofNat 16 (ls.idxOf w) := by
  apply Fin.ext
  change (positionTable 0 ls >>> (4 * w.val)) % 16 = ls.idxOf w % 16
  apply Nat.eq_of_testBit_eq
  intro j
  change (_ % 2 ^ 4).testBit j = (_ % 2 ^ 4).testBit j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hj : j < 4
  · simp only [hj, decide_true, Bool.true_and, Nat.testBit_shiftRight]
    simpa using testBit_positionTable ls nodup 0 (by omega) w on j hj
  · simp [hj]

/-- Compute the compact source permutation with a packed inverse index. -/
def relativeWireKey (t : OneTurnStage) (choice : Bool) (a : BitVec 24) : List (Fin 16) :=
  let table := positionTable 0 (remainingWires a)
  let inverse := (t.wirePerm choice).symm
  (remainingWires (binaryOption t choice a)).map fun w => positionIndex table (inverse w)

theorem relativeWireKey_eq (t : OneTurnStage) (choice : Bool) (a : BitVec 24)
    (ha : a.cpop.toNat = 8) :
    relativeWireKey t choice a = (List.finRange 16).map (relativeWire t choice a ha) := by
  calc
    relativeWireKey t choice a =
        (remainingWires (binaryOption t choice a)).map (fun w =>
          Fin.ofNat 16 ((remainingWires a).idxOf ((t.wirePerm choice).symm w))) := by
      simp only [relativeWireKey]
      apply List.map_congr_left
      intro w hw
      apply positionIndex_eq _ ((List.nodup_finRange 24).filter _) (remainingWires_length ha).le
      change (t.wirePerm choice).symm w ∈ remainingWires a
      rw [mem_remaining, ← binaryOption_bits]
      exact (mem_remaining w).mp hw
    _ = (List.finRange 16).map (relativeWire t choice a ha) := by
      have hb := (binaryOption_cpop t choice a).trans ha
      apply List.ext_getElem
      · simp [remainingWires_length hb]
      · intro i hi hj
        have h16 : i < 16 := by simpa using hj
        simp only [List.getElem_map, List.getElem_finRange]
        apply Fin.ext
        change (relativeWire t choice a ha ⟨i, h16⟩).val % 16 = _
        exact Nat.mod_eq_of_lt (Fin.isLt _)

def pickVerified (lookup : List (Fin 16) → Option VerifiedShuffle)
    (t : OneTurnStage) (choice : Bool) (a : BitVec 24) : Option (List Layer) :=
  if a.cpop.toNat = 8 then
    let key := relativeWireKey t choice a
    match lookup key with
    | none => none
    | some entry =>
      if (List.finRange 16).map entry.wire == key then
        some entry.layers
      else none
  else none

/-- An untrusted lookup may omit entries or return the wrong key. Either
case is treated as an empty reachable set. -/
def libraryPicker (lookup : List (Fin 16) → Option VerifiedShuffle) : SwitchPicker where
  pick := pickVerified lookup
  sound := by
    intro t choice a b ha hb hab layers h bitmap
    rw [pickVerified, ite_eq_left ha] at h
    dsimp only at h
    split at h
    · contradiction
    · rename_i entry _
      split at h
      · rename_i hw
        have hl : entry.layers = layers := Option.some.inj h
        subst layers
        have he : entry.wire = relativeWire t choice a ha := by
          have hkeys := beq_iff_eq.mp hw
          rw [relativeWireKey_eq t choice a ha, ← List.ofFn_eq_map, ← List.ofFn_eq_map] at hkeys
          exact List.ofFn_injective hkeys
        exact checked_row_pullback t choice a b ha hb hab _ (he ▸ entry.checked) bitmap
      · contradiction

def pullBitmap (picker : SwitchPicker) (rows : BitVec 24 → Nat)
    (t : OneTurnStage) (choice : Bool) (a : BitVec 24) : Nat :=
  let next := rows (binaryOption t choice a)
  if next = 0 then 0 else
    match picker.pick t choice a with
    | none => 0
    | some layers => PackedBitPerm.apply layers next

theorem pullBitmap_sound (picker : SwitchPicker) (rows : BitVec 24 → Nat)
    (t : OneTurnStage) (choice : Bool) (a b : BitVec 24)
    (ha : a.cpop.toNat = 8) (hb : b.cpop.toNat = 8) (hab : a &&& b = 0)
    (reachable : (pullBitmap picker rows t choice a).testBit (columnOrdinal a ha b) = true) :
    (rows (binaryOption t choice a)).testBit (columnOrdinal (binaryOption t choice a)
      ((binaryOption_cpop t choice a).trans ha) (binaryOption t choice b)) = true := by
  unfold pullBitmap at reachable
  dsimp only at reachable
  split at reachable
  · simp at reachable
  split at reachable
  · simp at reachable
  · rename_i layers hl
    rw [picker.sound t choice a b ha hb hab layers hl] at reachable
    exact reachable

def pullRow (picker : SwitchPicker) (rows : RowSet)
    (t : OneTurnStage) (choice : Bool) (a : BitVec 24) : Nat :=
  pullBitmap picker (readRow rows) t choice a

theorem pullRow_sound (picker : SwitchPicker) (rows : RowSet)
    (t : OneTurnStage) (choice : Bool) (a b : BitVec 24)
    (ha : a.cpop.toNat = 8) (hb : b.cpop.toNat = 8) (hab : a &&& b = 0)
    (reachable : (pullRow picker rows t choice a).testBit (columnOrdinal a ha b) = true) :
    readCell rows (binaryOption t choice a) (binaryOption t choice b)
      ((binaryOption_cpop t choice a).trans ha) = true :=
  pullBitmap_sound picker (readRow rows) t choice a b ha hb hab reachable

def stepRows (picker : SwitchPicker) (rows : RowSet) (t : OneTurnStage) : RowSet :=
  buildRows fun i =>
    let a := unrankBits 24 8 i
    pullRow picker rows t false a ||| pullRow picker rows t true a

private theorem readRow_step (picker : SwitchPicker) (rows : RowSet) (t : OneTurnStage)
    (a : BitVec 24) (ha : a.cpop.toNat = 8) :
    readRow (stepRows picker rows t) a =
      pullRow picker rows t false a ||| pullRow picker rows t true a := by
  have hi := rowOrdinal_lt a ha
  rw [readRow, stepRows, getRow_buildRows _ _ hi, rowOrdinal, unrankBits_rankBits a ha]

theorem targetWeight : groupTarget.1.cpop.toNat = 8 := by decide +kernel
theorem targetSecondWeight : groupTarget.2.cpop.toNat = 8 := by decide +kernel
theorem targetDisjoint : groupTarget.1 &&& groupTarget.2 = 0 := by decide +kernel

def targetRows : RowSet :=
  orRow emptyRows (rowOrdinal groupTarget.1)
    (2 ^ columnOrdinal groupTarget.1 targetWeight groupTarget.2)

private theorem targetRows_sound (a b : BitVec 24) (ha : a.cpop.toNat = 8)
    (hb : b.cpop.toNat = 8) (hab : a &&& b = 0)
    (h : readCell targetRows a b ha = true) : (a, b) = groupTarget := by
  obtain hn | ⟨he, hc⟩ := orRow_sound emptyRows (rowOrdinal groupTarget.1) _ _ _ h
  · simp only [getRow_emptyRows _ (rowOrdinal_lt a ha), Nat.zero_testBit] at hn
    cases hn
  · have ha' : a = groupTarget.1 := rowOrdinal_injective a groupTarget.1 ha targetWeight he.symm
    subst a
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hc
    exact Prod.ext rfl (columnOrdinal_injective _ _ _ ha hb targetSecondWeight hab targetDisjoint hc.symm)


def replayRows (picker : SwitchPicker) : List OneTurnStage → RowSet
  | [] => targetRows
  | t :: rest => stepRows picker (replayRows picker rest) t

/-- A set bit in the replay is a witness that the input routes to the target.
This holds for any checked supply of switch networks. -/
theorem replayRows_sound (picker : SwitchPicker) (stages : List OneTurnStage)
    (a b : BitVec 24) (ha : a.cpop.toNat = 8) (hb : b.cpop.toNat = 8) (hab : a &&& b = 0)
    (h : readCell (replayRows picker stages) a b ha = true) :
    Routes (stages.map ternaryOption) (a, b) groupTarget := by
  induction stages generalizing a b with
  | nil => exact targetRows_sound a b ha hb hab h
  | cons t stages ih =>
    simp only [replayRows, readCell, readRow_step picker _ t a ha, Nat.testBit_or,
      Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨false, ih _ _ _ ((binaryOption_cpop t false b).trans hb)
        (binaryOption_disjoint t false a b hab)
        (pullRow_sound picker _ t false a b ha hb hab h)⟩
    · exact ⟨true, ih _ _ _ ((binaryOption_cpop t true b).trans hb)
        (binaryOption_disjoint t true a b hab)
        (pullRow_sound picker _ t true a b ha hb hab h)⟩

end Rubik.Cube.Slotnet59
