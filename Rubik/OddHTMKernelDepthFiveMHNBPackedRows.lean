module

public import Rubik.OddHTMKernelDepthFiveMHNBSharedRows

/-! Decode the saved row sources and verify one cover for both MHNB cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo WordCertificate

structure MHNBRowPacket where
  corner : Fin 40320
  columnCount : Nat
  sourceCount : Nat
  sourceBits : Nat
  repairs : Bool

def MHNBRowPacket.sources (packet : MHNBRowPacket) : List (CosetColumnSource 85 × Nat) :=
  (List.range packet.sourceCount).map fun index =>
    let bits := packet.sourceBits >>> (68 * index)
    (⟨Fin.ofNat 85 (bits &&& 127), Fin.ofNat 40320 ((bits >>> 7) &&& 65535),
      Fin.ofNat 16 (bits >>> 23), bits.testBit 27, Fin.ofNat 40320 ((bits >>> 28) &&& 65535)⟩,
      (bits >>> 44) &&& 16777215)

def MHNBRowPacket.repairLanes (packet : MHNBRowPacket) (repairs : Fin 40320 → Fin 24 → Nat) :
    Fin 24 → Nat :=
  if packet.repairs then repairs packet.corner else fun _ => 0

def MHNBRowPacket.check (packet : MHNBRowPacket) (prior : Fin 85 → Fin 40320 → RawMixedRow)
    (repairs : Fin 40320 → Fin 24 → Nat) : Bool :=
  checkCosetMaskedCover mhnbSharedCorners mhnbSharedColumnRoute mhnbSharedLanePull prior packet.corner
    (packet.repairLanes repairs) packet.sources packet.columnCount

theorem MHNBRowPacket.check_sound (m : Fin 2) {prior : Fin 85 → Fin 40320 → RawMixedRow}
    {repairs : Fin 40320 → Fin 24 → Nat} {packet : MHNBRowPacket}
    (earlier : ∀ j c, (prior j c).Sound (mhnbSharedRadius j) c)
    (repairSound : ∀ c, RawCosetLaneSound (mhnbFamilyPosition m) 20 c (repairs c))
    (checked : packet.check prior repairs = true) :
    CosetRowSound (mhnbFamilyPosition m) 20 packet.corner physicalBits := by
  have patch : RawCosetLaneSound (mhnbFamilyPosition m) 20 packet.corner (packet.repairLanes repairs) := by
    unfold MHNBRowPacket.repairLanes
    split
    · exact repairSound packet.corner
    · intro g _ marked
      simp at marked
  exact checkCosetMaskedCover_sound (base := mhnbFamilyBase m) (entries := mhnbFamilyEntry m)
    (mhnbFamilyEntry_checked m) (mhnbFamilyEntry_fit m) (mhnbSharedCorners_correct m)
    (mhnbSharedColumnRoute_valid m) (mhnbSharedLanePull_correct m) earlier patch checked

theorem mhnbPackedRows_sound (m : Fin 2) {prior : Fin 85 → Fin 40320 → RawMixedRow}
    {repairs : Fin 40320 → Fin 24 → Nat} {packets : List MHNBRowPacket} {corner : Fin 40320}
    (earlier : ∀ j c, (prior j c).Sound (mhnbSharedRadius j) c)
    (repairSound : ∀ c, RawCosetLaneSound (mhnbFamilyPosition m) 20 c (repairs c))
    (checked : packets.all (fun packet => packet.check prior repairs) = true)
    (member : corner ∈ packets.map MHNBRowPacket.corner) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits := by
  obtain ⟨packet, used, rfl⟩ := List.mem_map.mp member
  exact MHNBRowPacket.check_sound m earlier repairSound (List.all_eq_true.mp checked packet used)

structure MHNBCheckedBatch (prior : Fin 85 → Fin 40320 → RawMixedRow)
    (repairs : Fin 40320 → Fin 24 → Nat) where
  packets : List MHNBRowPacket
  checked : packets.all (fun packet => packet.check prior repairs) = true

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
