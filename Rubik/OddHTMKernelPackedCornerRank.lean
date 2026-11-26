module

public import Rubik.OddHTMKernelCosetRecordedColumns
import Mathlib.Tactic

/-! Certify compact tables of the eight images of each corner permutation. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

def packedCornerPageRank (page : Fin 630) (slot : Fin 64) : Fin 40320 :=
  ⟨64 * page.val + slot.val, by have := page.isLt; have := slot.isLt; omega⟩

def packedCornerValue (contents : Nat) (slot : Fin 64) : Nat :=
  (contents >>> (24 * slot.val)) &&& (2^24-1)

def packedCornerImageAt (packed : Nat) (i : Fin 8) : Nat :=
  (packed >>> (3 * i.val)) &&& 7

def checkPackedCornerPage (page : Fin 630) (contents : Nat) : Bool :=
  (List.finRange 64).all fun slot =>
    let p := packedCornerValue contents slot
    (List.finRange 8).all fun i =>
      packedCornerImageAt p i == unrankImageAt 8 (packedCornerPageRank page slot).val i

def packedCornerRank (table : Fin 630 → Nat) (rank : Fin 40320) : Nat :=
  packedCornerValue (table ⟨rank.val / 64, by have := rank.isLt; omega⟩)
    ⟨rank.val % 64, Nat.mod_lt _ (by decide)⟩

theorem packedCornerRank_image {table : Fin 630 → Nat}
    (checked : ∀ page, checkPackedCornerPage page (table page) = true) (rank : Fin 40320) (i : Fin 8) :
    packedCornerImageAt (packedCornerRank table rank) i = unrankImageAt 8 rank.val i := by
  let page : Fin 630 := ⟨rank.val / 64, by have := rank.isLt; omega⟩
  let slot : Fin 64 := ⟨rank.val % 64, Nat.mod_lt _ (by decide)⟩
  have eq : packedCornerPageRank page slot = rank := Fin.ext (Nat.div_add_mod _ _)
  have check := List.all_eq_true.mp (List.all_eq_true.mp (checked page) slot (List.mem_finRange slot))
    i (List.mem_finRange i)
  rw [eq] at check
  exact beq_iff_eq.mp check

def CosetColumnSource.checkPacked {n : Nat} (table : Fin 630 → Nat)
    (images : Fin n → Vector (Fin 8) 8) (source : CosetColumnSource n) (corner : Fin 40320) : Bool :=
  let adjustment := images source.entry
  let base := packedCornerRank table corner
  let mapped := packedCornerRank table source.mappedCorner
  let anchor := packedCornerRank table source.anchor
  ((List.finRange 8).all fun i =>
    adjustment[(Fin.ofNat 8 (packedCornerImageAt base i)).val] ==
      Fin.ofNat 8 (packedCornerImageAt mapped i)) &&
  (List.finRange 8).all fun i =>
    let j := axialImage source.axis false i
    let k := axialImage source.axis false (Fin.ofNat 8 (packedCornerImageAt anchor i))
    if source.invert then packedCornerImageAt mapped k == j.val else packedCornerImageAt mapped j == k.val

theorem CosetColumnSource.checkPacked_eq {n : Nat} {table : Fin 630 → Nat}
    (checked : ∀ page, checkPackedCornerPage page (table page) = true)
    (images : Fin n → Vector (Fin 8) 8) (source : CosetColumnSource n) (corner : Fin 40320) :
    source.checkPacked table images corner = source.checkRecorded images corner := by
  simp only [checkPacked, checkRecorded, checkRecordedCornerTranslation, checkRecordedOrbitCorner,
    packedCornerRank_image checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
