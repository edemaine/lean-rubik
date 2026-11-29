module

public import Rubik.Slotnet59PackedReplay
import Mathlib.Tactic

/-! Check sparse reachability checkpoints independently. This lets an
external replay supply the packed rows of a stage without making the kernel
materialize the whole preceding search inside the same reduction. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

/-- A row records the reachable second masks for a fixed first mask. -/
structure RowPacket where
  mask : BitVec 24
  bitmap : Nat

/-- Externally generated checkpoints are stored as a tree keyed by first mask.
Lookup compares the key again at the leaf, regardless of how the tree was built. -/
inductive PacketTree where
  | empty
  | leaf (packet : RowPacket)
  | branch (boundary : Nat) (left right : PacketTree)

theorem targetBitmap_sound : BitmapSound (readRow targetRows) [] :=
  replayRows_sound (libraryPicker fun _ => none) []

/-- Look up a checkpoint row by its first mask. A missing row is empty. -/
def PacketTree.bitmap (packets : PacketTree) (a : BitVec 24) : Nat :=
  match packets with
  | .empty => 0
  | .leaf p => if p.mask == a then p.bitmap else 0
  | .branch boundary left right =>
    if a.toNat < boundary then left.bitmap a else right.bitmap a

def PacketTree.all (test : RowPacket → Bool) : PacketTree → Bool
  | .empty => true
  | .leaf p => test p
  | .branch _ left right => left.all test && right.all test

private theorem PacketTree.bitmap_sound (test : RowPacket → Bool) (packets : PacketTree)
    (checked : packets.all test = true) (a : BitVec 24) (i : Nat)
    (h : (packets.bitmap a).testBit i = true) :
    ∃ bits, test ⟨a, bits⟩ = true ∧ bits.testBit i = true := by
  induction packets with
  | empty => simp [bitmap] at h
  | leaf p =>
    obtain ⟨mask, bits⟩ := p
    unfold bitmap at h
    split at h
    · rename_i eq
      change (mask == a) = true at eq
      obtain rfl := beq_iff_eq.mp eq
      exact ⟨bits, checked, h⟩
    · simp at h
  | branch boundary left right ihLeft ihRight =>
    rw [all, Bool.and_eq_true] at checked
    unfold bitmap at h
    split at h
    · exact ihLeft checked.1 h
    · exact ihRight checked.2 h

/-- Each recorded bit must be in one of the checked pullbacks of its row. -/
def checkPackets (picker : SwitchPicker) (after : BitVec 24 → Nat) (t : OneTurnStage)
    (packets : PacketTree) : Bool :=
  packets.all fun p =>
    p.bitmap &&& (pullBitmap picker after t false p.mask |||
      pullBitmap picker after t true p.mask) == p.bitmap

/-- Accepted packets extend a sound checkpoint by one network stage. -/
theorem checkPackets_sound (picker : SwitchPicker) (after : BitVec 24 → Nat)
    (t : OneTurnStage) (rest : List OneTurnStage) (packets : PacketTree)
    (soundAfter : BitmapSound after rest) (checked : checkPackets picker after t packets = true) :
    BitmapSound packets.bitmap (t :: rest) := by
  intro a b ha hb hab h
  obtain ⟨bits, hcheck, hbit⟩ := packets.bitmap_sound _ checked a (columnOrdinal a ha b) h
  change (bits &&& (pullBitmap picker after t false a |||
    pullBitmap picker after t true a) == bits) = true at hcheck
  have he := congrArg (fun n => Nat.testBit n (columnOrdinal a ha b)) (beq_iff_eq.mp hcheck)
  simp only [Nat.testBit_and, Nat.testBit_or, hbit, Bool.true_and, Bool.or_eq_true] at he
  rcases he with hp | hp
  · exact ⟨false, soundAfter _ _ _ ((binaryOption_cpop t false b).trans hb)
      (binaryOption_disjoint t false a b hab) (pullBitmap_sound picker _ t false a b ha hb hab hp)⟩
  · exact ⟨true, soundAfter _ _ _ ((binaryOption_cpop t true b).trans hb)
      (binaryOption_disjoint t true a b hab) (pullBitmap_sound picker _ t true a b ha hb hab hp)⟩

end Rubik.Cube.Slotnet59
