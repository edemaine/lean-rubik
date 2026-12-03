module

public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! Count set bits by checking one packed lookup table for all byte values. -/

@[expose] public section

namespace Rubik.Network

def countSetBits (width bits : Nat) : Nat := (List.range width).countP bits.testBit

theorem countSetBits_split (lo hi bits : Nat) :
    countSetBits (lo + hi) bits = countSetBits lo bits + countSetBits hi (bits >>> lo) := by
  have h : (bits >>> lo).testBit = fun i => bits.testBit (lo + i) :=
    funext fun _ => Nat.testBit_shiftRight bits
  simp only [countSetBits, List.range_add, List.countP_append, List.countP_map,
    Function.comp_def, h]

/-- Split a sparse bitmap in halves, skipping chunks that contain no set bits.
The recursion depth bounds the chunk size left to the direct counter. -/
def countSetBitsSparse : Nat → Nat → Nat → Nat
  | 0, width, bits => countSetBits width bits
  | depth + 1, width, bits =>
    if bits = 0 then 0 else
      let low := width / 2
      let mask := (1 <<< low) - 1
      countSetBitsSparse depth low (bits &&& mask) +
        countSetBitsSparse depth (width - low) (bits >>> low)

theorem countSetBitsSparse_eq (depth width bits : Nat) :
    countSetBitsSparse depth width bits = countSetBits width bits := by
  induction depth generalizing width bits with
  | zero => rfl
  | succ depth ih =>
    by_cases h : bits = 0
    · subst bits
      have hz : (0 : Nat).testBit = fun _ => false := funext Nat.zero_testBit
      simp [countSetBitsSparse, countSetBits, hz]
    · rw [countSetBitsSparse, ite_eq_right h]
      let low := width / 2
      change countSetBitsSparse depth low (bits &&& ((1 <<< low) - 1)) +
        countSetBitsSparse depth (width - low) (bits >>> low) = _
      rw [ih, ih]
      have hs : low + (width - low) = width := Nat.add_sub_of_le (Nat.div_le_self _ _)
      have hm : countSetBits low (bits &&& ((1 <<< low) - 1)) = countSetBits low bits := by
        unfold countSetBits
        apply List.countP_congr
        intro i hi
        have hlt := List.mem_range.mp hi
        simp [Nat.testBit_and, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hlt]
      rw [hm, ← countSetBits_split, hs]

def packedByteCounts : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

def byteCount (n : Nat) : Nat := (packedByteCounts >>> (4 * n)) % 16

set_option maxRecDepth 8192 in
private theorem byteCount_checked :
    (List.finRange 256).all (fun i => byteCount i.val == countSetBits 8 i.val) = true := by
  decide +kernel

theorem byteCount_eq {n : Nat} (h : n < 256) : byteCount n = countSetBits 8 n :=
  beq_iff_eq.mp (List.all_eq_true.mp byteCount_checked ⟨n, h⟩ (List.mem_finRange _))

def countBytes : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, bits => if bits = 0 then 0 else byteCount (bits % 256) + countBytes n (bits >>> 8)

private theorem countSetBits_mod_byte (bits : Nat) : countSetBits 8 (bits % 256) = countSetBits 8 bits := by
  unfold countSetBits
  apply List.countP_congr
  intro i hi
  have h := List.mem_range.mp hi
  rw [show 256 = (2 : Nat) ^ 8 by decide, Nat.testBit_mod_two_pow]
  simp only [h, decide_true, Bool.true_and]

theorem countBytes_eq (n bits : Nat) : countBytes n bits = countSetBits (8 * n) bits := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    by_cases h : bits = 0
    · subst bits
      have hz : (0 : Nat).testBit = fun _ => false := funext Nat.zero_testBit
      simp [countBytes, countSetBits, hz]
    rw [countBytes, ite_eq_right h, ih, byteCount_eq (Nat.mod_lt _ (by decide)), countSetBits_mod_byte,
      Nat.mul_succ, Nat.add_comm (8 * n) 8, countSetBits_split]

theorem card_setBits (width bits : Nat) :
    Nat.card {i : Fin width // bits.testBit i.val = true} = countSetBits width bits := by
  let xs := (List.finRange width).filter fun i => bits.testBit i.val
  have hn : xs.Nodup := (List.nodup_finRange _).filter _
  have hmem (i : Fin width) : i ∈ xs.toFinset ↔ bits.testBit i.val = true := by simp [xs]
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype _ hmem, List.toFinset_card_of_nodup hn]
  change ((List.finRange width).filter fun i => bits.testBit i.val).length = countSetBits width bits
  rw [← List.countP_eq_length_filter]
  unfold countSetBits
  rw [show List.range width = (List.finRange width).map Fin.val by simp, List.countP_map]
  rfl

end Rubik.Network
