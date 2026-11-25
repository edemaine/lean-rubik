module

public import Rubik.OddHTMCoverView
public meta import Rubik.OddHTMCoverView
import Init.Data.ByteArray.Lemmas
import Mathlib.Tactic

/-! Expand the published edge-cover choices using the 16 axial symmetries.
The trits are from https://cube20.org/src/bestsol.h (SHA-256
52f21d262cae0e03df94810de56b2f17675228182aaa2af7685ad4533988465a),
in the edge-coordinate order of sections 75–80 of hcoset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def publishedTrits : ByteArray := (include_str "OddHTMCoverChoices.txt").toUTF8

def middleOrder (m : EdgeMask) : EdgeMask := (m >>> 4) ||| (m <<< 8)
def middleAt (q : EdgeMask) : EdgeMask := (q <<< 4) ||| (q >>> 8)

def middleMasks : List EdgeMask :=
  (List.range 4096).filterMap fun i =>
    let m := middleAt (BitVec.ofNat 12 i)
    if m.cpop.toNat == 4 then some m else none

def completeFlips (i : ℕ) : EdgeMask :=
  let b := BitVec.ofNat 12 (i % 2048)
  BitVec.ofNat 12 (b.toNat + (b.cpop.toNat % 2) * 2048)

def flipMasks : List EdgeMask := (List.range 2048).map completeFlips

theorem middleAt_middleOrder (m : EdgeMask) : middleAt (middleOrder m) = m := by
  have h (i : Fin 12) :
      (middleAt (middleOrder m)).getLsbD i.val = m.getLsbD i.val := by
    fin_cases i <;> simp [middleAt, middleOrder]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h ⟨i, hi⟩

theorem mem_middleMasks (m : EdgeMask) (hm : m.cpop.toNat = 4) : m ∈ middleMasks := by
  apply List.mem_filterMap.mpr
  refine ⟨(middleOrder m).toNat, List.mem_range.mpr (middleOrder m).isLt, ?_⟩
  have hnat : BitVec.ofNat 12 (middleOrder m).toNat = middleOrder m := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (middleOrder m).isLt]
  simp [hnat, middleAt_middleOrder, hm]

private theorem completeFlips_even (m : EdgeMask) (hm : m.cpop.toNat % 2 = 0) :
    completeFlips m.toNat = m := by
  let lo : BitVec 11 := m.setWidth 11
  let hi := m.msb
  have hfull : BitVec.cons hi lo = m := BitVec.cons_msb_setWidth m
  have hlo : lo.toNat = m.toNat % 2048 := rfl
  have hsmall : lo.toNat < 4096 := by
    have h := lo.isLt
    omega
  have hbase : BitVec.ofNat 12 (m.toNat % 2048) = BitVec.cons false lo := by
    rw [← hlo]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall, BitVec.toNat_cons',
      Bool.toNat_false, Nat.zero_shiftLeft, Nat.zero_add]
  have hbits : m.cpop.toNat = hi.toNat + lo.cpop.toNat := by
    have h := congrArg (fun x => (BitVec.cpop x).toNat) hfull
    simpa only [BitVec.toNat_cpop_cons] using h.symm
  have hparity : lo.cpop.toNat % 2 = hi.toNat := by
    rw [hbits] at hm
    cases h : hi <;> simp only [h, Bool.toNat_true, Bool.toNat_false] at hm ⊢ <;> omega
  have hvalue : m.toNat = hi.toNat * 2048 + lo.toNat := by
    have h := congrArg BitVec.toNat hfull
    simpa only [BitVec.toNat_cons', Nat.shiftLeft_eq] using h.symm
  apply BitVec.eq_of_toNat_eq
  rw [completeFlips, hbase, BitVec.toNat_ofNat, BitVec.toNat_cpop_cons, BitVec.toNat_cons']
  simp only [Bool.toNat_false, Nat.zero_shiftLeft, Nat.zero_add, hparity]
  rw [show lo.toNat + hi.toNat * 2048 = m.toNat by omega, Nat.mod_eq_of_lt m.isLt]

theorem mem_flipMasks (m : EdgeMask) (hm : m.cpop.toNat % 2 = 0) : m ∈ flipMasks := by
  have he := completeFlips_even m hm
  apply List.mem_map.mpr
  refine ⟨m.toNat % 2048, List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  simpa only [completeFlips, Nat.mod_mod] using he

/-- Numeric order is first the low eleven edge flips, then the middle group
in its cyclic bit order. Leave gaps for masks that do not contain four edges. -/
def CoverKey.code (k : CoverKey) : ℕ :=
  (k.2.toNat % 2048) * 4096 + (middleOrder k.1).toNat

def keyCapacity : ℕ := 2048 * 4096

theorem code_lt (k : CoverKey) : k.code < keyCapacity := by
  have h₁ := Nat.mod_lt k.2.toNat (by decide : 0 < 2048)
  have h₂ := (middleOrder k.1).isLt
  unfold CoverKey.code keyCapacity
  omega

def axialViews : List CoverView := axialSymmetries.map coverView

def preparedAxialViews : Array (List PreparedCoverView) :=
  maskTable fun middle => axialViews.map fun v => axialPrepare v middle

def canonicalCode (cache : Array (List PreparedCoverView)) (k : CoverKey) : ℕ :=
  (cache[k.1.toNat]?.getD []).foldl (fun n view => min n (view.key k.2).code) k.code

/-- Visit the keys in the lexicographic order used for the source trits. -/
def foldKeys {A : Type} (f : A → CoverKey → A) (a : A) : A :=
  flipMasks.foldl (fun a flips => middleMasks.foldl (fun a middle => f a (middle, flips)) a) a

structure CoverTable where
  flags : ByteArray
  representatives : ℕ

def expandCover (data : ByteArray) : CoverTable := Id.run do
  let cache := preparedAxialViews
  let (canonicalFlags, cursor, aliases) := foldKeys (A := ByteArray × ℕ × Array ℕ) (fun (flags, cursor, aliases) key =>
    let i := key.code
    let c := canonicalCode cache key
    let aliases := aliases.set! i c
    if i = c then
      let flag := ((data[cursor]?.getD 48) - 48)
      (flags.set! c flag, cursor + 1, aliases)
    else (flags, cursor, aliases))
    (ByteArray.mk (Array.replicate keyCapacity 0), (0 : ℕ), Array.replicate keyCapacity (0 : ℕ))
  let flags := foldKeys (A := ByteArray) (fun flags key =>
    flags.set! key.code (canonicalFlags[aliases[key.code]?.getD 0]?.getD 0))
    (ByteArray.mk (Array.replicate keyCapacity 0))
  return ⟨flags, cursor⟩

def publishedCover : CoverTable := expandCover publishedTrits

def CoverTable.selected (t : CoverTable) (key : CoverKey) : Bool :=
  (t.flags[key.code]?.getD 0) != 0

end Rubik.Cube.Odd.HTM
