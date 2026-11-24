module

public import Init.Data.ByteArray.Basic
public import Init.Data.Nat.Fold

/-! The hot loop of the phase-two bitmap. Each pair of corner and edge
permutations occupies a two-byte row, with twelve usable bits. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CosetBitmap

abbrev rowCount : Nat := 40320 * 40320

@[inline] def readRow (bytes : @& ByteArray) (row : Nat) : UInt16 :=
  (bytes[2 * row]!).toUInt16 ||| ((bytes[2 * row + 1]!).toUInt16 <<< 8)

@[inline] def pushRow (bytes : ByteArray) (bits : UInt16) : ByteArray :=
  (bytes.push bits.toUInt8).push ((bits >>> 8).toUInt8)

@[inline] def rowIndex (corner edge : Nat) : Nat := corner * 40320 + edge

structure RowPull where
  corner : Vector Nat 40320
  edge : Vector Nat 40320
  mask : Vector UInt16 4096

@[inline] def RowPull.sourceRow (pull : @& RowPull) (corner edge : Fin 40320) : Nat :=
  pull.corner[corner.val] + pull.edge[edge.val]

@[inline] def RowPull.bits (pull : @& RowPull) (bits : UInt16) : UInt16 :=
  pull.mask[(bits &&& 4095).toNat]!

/-- Gather an entire row from the preceding layer. The four unused high
bits play no role. A saturated row can skip the remaining moves. -/
def gatherRow (pulls : @& List RowPull) (bytes : @& ByteArray) (corner edge : Fin 40320) : UInt16 :=
  pulls.foldl (fun bits pull =>
    if bits == 4095 then bits
    else bits ||| pull.bits (readRow bytes (pull.sourceRow corner edge)))
    (readRow bytes (rowIndex corner.val edge.val))

@[inline] def appendRows (n : Nat) (f : Fin n → UInt16) (out : ByteArray) : ByteArray :=
  n.fold (fun i hi acc => pushRow acc (f ⟨i, hi⟩)) out

/-- Generate contiguous output rows while sharing the source for the pass. -/
def gatherRows (pulls : @& List RowPull) (bytes : @& ByteArray) : ByteArray :=
  (40320 : Nat).fold (fun c hc out =>
    appendRows 40320 (gatherRow pulls bytes ⟨c, hc⟩) out)
    (ByteArray.emptyWithCapacity (2 * rowCount))

def singletonRows (row : Nat) (bits : UInt16) : ByteArray :=
  appendRows rowCount (fun r => if r.val = row then bits else 0)
    (ByteArray.emptyWithCapacity (2 * rowCount))

def fullRows (bytes : @& ByteArray) : Bool :=
  rowCount.fold (fun i _ full => full && readRow bytes i == 4095) true

end Rubik.Cube.Odd.HTM.CosetBitmap
