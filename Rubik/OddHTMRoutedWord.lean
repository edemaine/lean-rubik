module

public import Rubik.OddHTMPackedWordCertificate
public import Rubik.PackedBitRows
import Mathlib.Tactic

/-! Replay an offline solution certificate by routing entire packed sticker images.
A move permutes the 54 six-bit lanes of the accumulated permutation. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

open Network

def moveRoutes : Vector (List BitRouteStage) 18 := #v[
  [⟨30, 0xffffc0000000000000000000000000000000000000000000000000000000000000000⟩, ⟨48, 0xfff000000000000000000000000000000000000000000000000000000000⟩, ⟨12, 0x3f00000000003f000000000000000000000000000000000000000000000000000000000000000⟩, ⟨18, 0x3f00000000003f000000000000000000000000000000000000000000000000000000000000⟩, ⟨24, 0xfc0000000000fc0000000fff000000000000000000000000000000000000000000000000000⟩, ⟨60, 0xfff000000000000000000000000000000000000000000000000000000⟩],
  [⟨12, 0xfff000000000000000000000000000000000000000000000000000⟩, ⟨30, 0xffffc0000000000000000000000000000000000000000000000000000000000000000⟩, ⟨48, 0xfff000000000000000000000000000000000000000000000000000000000⟩, ⟨66, 0x3ffff000000000000000000000000000000000000000000000000000000000000⟩],
  [⟨30, 0xffffc0000000000000000000000000000000000000000000000000000000000000000⟩, ⟨48, 0xfff000000000000000000000000000000000000000000000000000000000⟩, ⟨12, 0xfff000000000000000000000000000000000000000000000000000000⟩, ⟨42, 0xfc003f000000000000000000000000000000000000000000000000000000000000000⟩, ⟨48, 0xfc003f000000000000000000000000000000000000000000000000000000000000⟩, ⟨54, 0x3f000fc0000000000000000000000000000000000000000000000000000000000000⟩, ⟨72, 0xfff000000000000000000000000000000000000000000000000000⟩],
  [⟨30, 0x3ffff000000000000000000000000000000000⟩, ⟨48, 0x3ffc0000000000000000000000000⟩, ⟨12, 0xfc0000000000fc0000000000000000000000000000000⟩, ⟨18, 0xfc0000000000fc0000000000000000000000000000⟩, ⟨24, 0x3f00000000003f00000003ffc0000000000000000000⟩, ⟨60, 0x3ffc0000000000000000000000⟩],
  [⟨12, 0x3ffc0000000000000000000⟩, ⟨30, 0x3ffff000000000000000000000000000000000⟩, ⟨48, 0x3ffc0000000000000000000000000⟩, ⟨66, 0xffffc0000000000000000000000000000⟩],
  [⟨30, 0x3ffff000000000000000000000000000000000⟩, ⟨48, 0x3ffc0000000000000000000000000⟩, ⟨12, 0x3ffc0000000000000000000000⟩, ⟨42, 0x3f000fc0000000000000000000000000000000⟩, ⟨48, 0x3f000fc0000000000000000000000000000⟩, ⟨54, 0xfc003f000000000000000000000000000000⟩, ⟨72, 0x3ffc0000000000000000000⟩],
  [⟨108, 0x3ffff000000000000000000000000000000000000000000000⟩, ⟨126, 0x3ffc0000000000000000000000000000000000000⟩, ⟨84, 0xfc0000000000000000⟩, ⟨96, 0x3f000000000000000⟩, ⟨114, 0x3f000fc0000000000000000000000000000000000000000000⟩, ⟨126, 0xfc003f000000000000000000000000000000000000000000⟩, ⟨138, 0x3f000fc0000000000000000000000000000000000000000⟩, ⟨222, 0xfc0000000000000⟩, ⟨234, 0x3f000000000000⟩],
  [⟨12, 0xfff000000000000⟩, ⟨108, 0x3ffff000000000000000000000000000000000000000000000⟩, ⟨126, 0x3ffc0000000000000000000000000000000000000⟩, ⟨144, 0xffffc0000000000000000000000000000000000000000⟩],
  [⟨108, 0x3ffff000000000000000000000000000000000000000000000⟩, ⟨126, 0x3ffc0000000000000000000000000000000000000⟩, ⟨6, 0x3f000000000000000000000000000000fc0000000000000000000000000000000000000000000⟩, ⟨18, 0xfc000000000000000000000000000003f000000000000000000000000000000000000000000⟩, ⟨30, 0x3f000000000000000000000000000000fc0000000000000000000000000000000000000000⟩, ⟨96, 0xfc0000000000000⟩, ⟨108, 0x3f000000000000⟩, ⟨210, 0xfc0000000000000000⟩, ⟨222, 0x3f000000000000000⟩],
  [⟨108, 0x3ffff000000000000000000000000000000000⟩, ⟨126, 0x3ffc0000000000000000000000000⟩, ⟨66, 0x3f000000000⟩, ⟨78, 0xfc0000000⟩, ⟨114, 0x3f000fc0000000000000000000000000000000⟩, ⟨126, 0xfc003f000000000000000000000000000000⟩, ⟨138, 0x3f000fc0000000000000000000000000000⟩, ⟨204, 0x3f000000⟩, ⟨216, 0xfc0000⟩],
  [⟨12, 0x3ffc0000⟩, ⟨108, 0x3ffff000000000000000000000000000000000⟩, ⟨126, 0x3ffc0000000000000000000000000⟩, ⟨144, 0xffffc0000000000000000000000000000⟩],
  [⟨108, 0x3ffff000000000000000000000000000000000⟩, ⟨126, 0x3ffc0000000000000000000000000⟩, ⟨6, 0x3f000000000000000000000000000000fc0000000000000000000000000000000⟩, ⟨18, 0xfc000000000000000000000000000003f000000000000000000000000000000⟩, ⟨30, 0x3f000000000000000000000000000000fc0000000000000000000000000000⟩, ⟨78, 0x3f000000⟩, ⟨90, 0xfc0000⟩, ⟨192, 0x3f000000000⟩, ⟨204, 0xfc0000000⟩],
  [⟨78, 0x3ffff000000000000000000000000000000000000000000000⟩, ⟨126, 0x3ffc0000000000000000000000⟩, ⟨42, 0x3f000000000000000000000000000000fc0000000000000000000000000000000000⟩, ⟨48, 0xfc000000000000000000000000000003f000000000000000000000000000000000000⟩, ⟨54, 0xfc000000000000000000000000000003f000000000000000000000000000000000⟩, ⟨60, 0x3ffc0000000⟩, ⟨156, 0xfff000000000000000⟩],
  [⟨30, 0x3ffc0000000⟩, ⟨78, 0x3ffff000000000000000000000000000000000000000000000⟩, ⟨126, 0x3ffc0000000000000000000000⟩, ⟨174, 0x3ffff000000000000000000000000000000000⟩],
  [⟨78, 0x3ffff000000000000000000000000000000000000000000000⟩, ⟨126, 0x3ffc0000000000000000000000⟩, ⟨30, 0xfff000000000000000⟩, ⟨120, 0xfc0000000000fc0000000000000000000000000000000000⟩, ⟨126, 0x3f00000000003f000000000000000000000000000000000000⟩, ⟨132, 0x3f00000000003f000000000000000000000000000000000⟩, ⟨186, 0x3ffc0000000⟩],
  [⟨78, 0xffffc0000000000000000000000000000000000000000⟩, ⟨126, 0x3ffc0000000000000000000⟩, ⟨42, 0xfc000000000000000000000000000003f000000000000000000000000000000⟩, ⟨48, 0x3f000000000000000000000000000000fc0000000000000000000000000000000⟩, ⟨54, 0x3f000000000000000000000000000000fc0000000000000000000000000000⟩, ⟨60, 0x3ffc0000⟩, ⟨156, 0xfff000000000000⟩],
  [⟨30, 0x3ffc0000⟩, ⟨78, 0xffffc0000000000000000000000000000000000000000⟩, ⟨126, 0x3ffc0000000000000000000⟩, ⟨174, 0xffffc0000000000000000000000000000⟩],
  [⟨78, 0xffffc0000000000000000000000000000000000000000⟩, ⟨126, 0x3ffc0000000000000000000⟩, ⟨30, 0xfff000000000000⟩, ⟨120, 0x3f00000000003f000000000000000000000000000000⟩, ⟨126, 0xfc0000000000fc0000000000000000000000000000000⟩, ⟨132, 0xfc0000000000fc0000000000000000000000000000⟩, ⟨186, 0x3ffc0000⟩]
]

def identityCode : Nat := 0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040

def turnRoute (t : Fin 18) : List BitRouteStage := moveRoutes[t.val]

private def checkRoute (t : Fin 18) : Bool :=
  (turnRoute t).all (fun s => s.valid && decide (s.lower <<< s.distance < 2 ^ 324)) &&
    (List.finRange 324).all fun j =>
      let i : Fin 54 := ⟨j.val / 6, by have := j.isLt; omega⟩
      routeIndex (turnRoute t) j.val == 6 * (packedMoveAt t i).val + j.val % 6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem checkRoute_true (t : Fin 18) : checkRoute t = true := by
  fin_cases t <;> decide +kernel

private theorem turnRoute_testBit (t : Fin 18) (bits : Nat) (i : Fin 54) (j : Fin 6) :
    (applyRowsRoute 324 1 (turnRoute t) bits).testBit (6 * i.val + j.val) =
      bits.testBit (6 * (packedMoveAt t i).val + j.val) := by
  have hb : 6 * i.val + j.val < 324 := by have := i.isLt; have := j.isLt; omega
  obtain ⟨hs, hi⟩ := Bool.and_eq_true_iff.mp (checkRoute_true t)
  have hstage (s : BitRouteStage) (h : s ∈ turnRoute t) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs s h)
  have he := applyRowsRoute_testBit 324 1 (turnRoute t) (fun s h => (hstage s h).1)
    (fun s h => of_decide_eq_true (hstage s h).2) bits 0 _ (by decide) hb
  simp only [Nat.mul_zero, Nat.zero_add] at he
  rw [he]
  congr 1
  have hr := beq_iff_eq.mp (List.all_eq_true.mp hi ⟨_, hb⟩ (List.mem_finRange _))
  have hdiv : (6 * i.val + j.val) / 6 = i.val := by have := j.isLt; omega
  have hmod : (6 * i.val + j.val) % 6 = j.val := by have := j.isLt; omega
  simpa only [hdiv, hmod, Fin.eta] using hr

/-- The packed code records all six bits of each sticker image. -/
def ImageBits (code : Nat) (images : Images) : Prop :=
  ∀ (i : Fin 54) (j : Fin 6),
    code.testBit (6 * i.val + j.val) = images[i.val].val.testBit j.val

theorem ImageBits.image_eq {code : Nat} {images : Images}
    (h : ImageBits code images) (i : Fin 54) : imageAt code i = images[i.val] := by
  have hpow : 64 ^ i.val = 2 ^ (6 * i.val) := by rw [Nat.pow_mul]
  have he : code / 64 ^ i.val % 64 = images[i.val].val := by
    rw [hpow, ← Nat.shiftRight_eq_div_pow]
    apply Nat.eq_of_testBit_eq
    intro j
    change ((code >>> (6 * i.val)) % 2 ^ 6).testBit j = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hj : j < 6
    · simpa only [hj, decide_true, Bool.true_and] using h i ⟨j, hj⟩
    · have hb := images[i.val].isLt
      have hlt : images[i.val].val < 2 ^ j :=
        lt_of_lt_of_le (by omega : images[i.val].val < 2 ^ 6)
          (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [hj, decide_false, Bool.false_and, Nat.testBit_lt_two_pow hlt]
  apply Fin.ext
  simp only [imageAt, Fin.val_ofNat, he, Nat.mod_eq_of_lt (images[i.val].isLt)]

theorem ImageBits.images_eq {code : Nat} {a b : Images}
    (ha : ImageBits code a) (hb : ImageBits code b) : a = b := by
  apply Vector.ext
  intro i hi
  exact (ha.image_eq ⟨i, hi⟩).symm.trans (hb.image_eq ⟨i, hi⟩)

private theorem identityCode_spec : ImageBits identityCode identity := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Read the written solution from its least significant five-bit move first. -/
def routedWordImages : Nat → Nat → Nat
  | 0, _ => identityCode
  | n + 1, code =>
    let t := Fin.ofNat 18 (code % 32)
    applyRowsRoute 324 1 (turnRoute t) (routedWordImages n (code / 32))

theorem routedWordImages_spec (n code : Nat) :
    ImageBits (routedWordImages n code) (wordImages (decodeWord n code)) := by
  induction n generalizing code with
  | zero => exact identityCode_spec
  | succ n ih =>
    intro i j
    simp only [routedWordImages, turnRoute_testBit, decodeWord, wordImages, compose,
      Vector.getElem_ofFn, packedMoveAt_eq]
    exact ih (code / 32) _ j

/-- A stored solution is checked against its target's inverse sticker images. -/
def checkRoutedWord (budget turns word inverseImages : Nat) : Bool :=
  decide (turns ≤ budget) && (routedWordImages turns word == inverseImages)

theorem checkRoutedWord_sound {budget turns word inverseImages : Nat}
    (h : checkRoutedWord budget turns word inverseImages = true)
    {p : PositionPerm} {images : Images} (hp : Matches images p⁻¹)
    (hi : ImageBits inverseImages images) : SolvedBy budget p := by
  obtain ⟨hlen, he⟩ := Bool.and_eq_true_iff.mp h
  have heq := (routedWordImages_spec turns word).images_eq
    (beq_iff_eq.mp he ▸ hi)
  have hpos := Matches.eq (word_matches (decodeWord turns word)) (heq.symm ▸ hp)
  refine ⟨(decodeWord turns word).map turnAt, ?_, ?_⟩
  · simpa only [List.length_map, decodeWord_length] using of_decide_eq_true hlen
  · rw [hpos, inv_mul_cancel]

end Rubik.Cube.Odd.HTM.WordCertificate
