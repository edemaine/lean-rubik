module

public import Rubik.OddHTMRoutedPhaseRawMixed

/-! Reuse checked subgroup rows through an index supplied with the certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

structure RawMixedRowReference (layer : Fin 40320 → RawMixedRow) where
  corner : Fin 40320
  row : RawMixedRow
  row_eq : row = layer corner

/-- Store the decoded column bits alongside the saved lane data. -/
def RawMixedRowReference.withColumns {layer : Fin 40320 → RawMixedRow}
    (saved : RawMixedRowReference layer) (columns : Nat)
    (checked : columns = saved.row.1) : RawMixedRowReference layer := by
  have same : (columns, saved.row.2) = saved.row :=
    Prod.ext checked (Eq.refl saved.row.2)
  exact ⟨saved.corner, (columns, saved.row.2), same.trans saved.row_eq⟩

structure IndexedRawMixedLayer (layer : Fin 40320 → RawMixedRow) (pages : Nat) where
  index : Vector Nat 630
  rows : Vector (Vector (RawMixedRowReference layer) 32) pages

def IndexedRawMixedLayer.lookup {layer : Fin 40320 → RawMixedRow} {pages : Nat}
    (saved : IndexedRawMixedLayer layer pages) (corner : Fin 40320) : RawMixedRow :=
  let indexPage : Fin 630 := ⟨corner.val / 64, by have := corner.isLt; omega⟩
  let address := (saved.index.get indexPage >>> (16 * (corner.val % 64))) &&& 65535
  if room : address / 32 < pages then
    let ref := (saved.rows.get ⟨address / 32, room⟩).get (Fin.ofNat 32 address)
    if ref.corner = corner then ref.row else layer corner
  else layer corner

theorem IndexedRawMixedLayer.lookup_eq {layer : Fin 40320 → RawMixedRow} {pages : Nat}
    (saved : IndexedRawMixedLayer layer pages) (corner : Fin 40320) : saved.lookup corner = layer corner := by
  dsimp only [IndexedRawMixedLayer.lookup]
  split
  · split
    · rename_i same
      exact (RawMixedRowReference.row_eq _).trans (congrArg layer same)
    · rfl
  · rfl

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
