module

public import Rubik.OddHTMKernelPhase17Orbit
public import Rubik.OddHTMKernelCosetPoints
public import Rubik.OddHTMPhaseTwoExceptionWords
import Mathlib.Tactic

/-! Check the four symmetry steps on the finite exception set by comparing sticker images. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap KernelCover WordCertificate

structure ExceptionImage where
  coord : DensePhaseTwo
  word : Nat
  bits : Nat

def ExceptionImage.check (e : ExceptionImage) : Bool :=
  (routedWordImages 18 e.word == e.bits) && checkPhaseLabels e.bits &&
    (packedPhaseRanks e.bits == (e.coord.1.val, e.coord.2.1.val, e.coord.2.2.val))

/-- The packed images and the coordinate identify one and the same subgroup element. -/
theorem ExceptionImage.identifies {e : ExceptionImage} (ok : e.check = true) :
    ∃ g : preservedPhase, rowCoords g = e.coord ∧ ∀ i : Fin 54, stickerAt (imageAt e.bits i) = g.val (stickerAt i) := by
  simp only [ExceptionImage.check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨images, labels⟩, coords⟩ := ok
  let w := decodeWord 18 e.word
  have hbits : ImageBits e.bits (wordImages w) := images ▸ routedWordImages_spec 18 e.word
  have hmatch := word_matches w
  let g : preservedPhase := ⟨eval action (w.map turnAt), word_mem_cubeGroup _, checkPhaseLabels_sound hbits hmatch labels⟩
  have hr := packedPhaseRanks_eq hbits (g := g) hmatch
  rw [coords] at hr
  refine ⟨g, ?_, fun i => (congrArg stickerAt (hbits.image_eq i)).trans (hmatch i)⟩
  exact Prod.ext (Fin.ext (congrArg Prod.fst hr).symm)
    (Prod.ext (Fin.ext (congrArg (fun x : Nat × Nat × Nat => x.2.1) hr).symm)
      (Fin.ext (congrArg (fun x : Nat × Nat × Nat => x.2.2) hr).symm))

def checkInverseImages (a b : Nat) : Bool :=
  (List.finRange 54).all fun i => imageAt a (imageAt b i) == i

def checkConjugateImages (a b s : Nat) : Bool :=
  (List.finRange 54).all fun i => imageAt a (imageAt s i) == imageAt s (imageAt b i)

theorem checkInverseImages_sound {a b : Nat} {g h : preservedPhase}
    (ha : ∀ i : Fin 54, stickerAt (imageAt a i) = g.val (stickerAt i))
    (hb : ∀ i : Fin 54, stickerAt (imageAt b i) = h.val (stickerAt i))
    (ok : checkInverseImages a b = true) : g⁻¹ = h := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨i, rfl⟩ := stickerAt_surjective x
  have he := congrArg stickerAt (beq_iff_eq.mp (List.all_eq_true.mp ok i (List.mem_finRange i)))
  rw [ha, hb] at he
  exact g.val.symm_apply_eq.mpr he.symm

theorem checkConjugateImages_sound {a b code : Nat} {g h : preservedPhase} {s : AxialSymmetry}
    (ha : ∀ i : Fin 54, stickerAt (imageAt a i) = g.val (stickerAt i))
    (hb : ∀ i : Fin 54, stickerAt (imageAt b i) = h.val (stickerAt i))
    (hs : ∀ i : Fin 54, stickerAt (imageAt code i) = s.val (stickerAt i))
    (ok : checkConjugateImages a b code = true) : axialConjugate s g = h := by
  apply Subtype.ext
  change s.val⁻¹ * g.val * s.val = h.val
  have he : g.val * s.val = s.val * h.val := by
    apply Equiv.ext
    intro x
    obtain ⟨i, rfl⟩ := stickerAt_surjective x
    have hi := congrArg stickerAt (beq_iff_eq.mp (List.all_eq_true.mp ok i (List.mem_finRange i)))
    rw [ha, hs, hs, hb] at hi
    exact hi
  rw [mul_assoc, he, inv_mul_cancel_left]

theorem exceptionInv_of_images {entries : List ExceptionImage}
    (coords : entries.map ExceptionImage.coord = radius17Exceptions)
    (valid : ∀ e ∈ entries, e.check = true)
    (closed : ∀ e ∈ entries, ∃ f ∈ entries, checkInverseImages e.bits f.bits = true) :
    PreservesExceptions Inv.inv := by
  intro g hg
  obtain ⟨e, he, hc⟩ := List.mem_map.mp (coords.symm ▸ hg)
  obtain ⟨p, hp, hm⟩ := ExceptionImage.identifies (valid e he)
  have eq : p = g := (densePhaseTwo.injective.comp phaseCoordinates_bijective.1) (hp.trans hc)
  obtain ⟨f, hf, test⟩ := closed e he
  obtain ⟨q, hq, hn⟩ := ExceptionImage.identifies (valid f hf)
  have step := checkInverseImages_sound hm hn test
  rw [← eq, step, hq, ← coords]
  exact List.mem_map_of_mem hf

theorem exceptionAxial_of_images {entries : List ExceptionImage}
    (coords : entries.map ExceptionImage.coord = radius17Exceptions)
    (valid : ∀ e ∈ entries, e.check = true) {s : AxialSymmetry} {code : Nat}
    (hs : ∀ i : Fin 54, stickerAt (imageAt code i) = s.val (stickerAt i))
    (closed : ∀ e ∈ entries, ∃ f ∈ entries, checkConjugateImages e.bits f.bits code = true) :
    PreservesExceptions (axialConjugate s) := by
  intro g hg
  obtain ⟨e, he, hc⟩ := List.mem_map.mp (coords.symm ▸ hg)
  obtain ⟨p, hp, hm⟩ := ExceptionImage.identifies (valid e he)
  have eq : p = g := (densePhaseTwo.injective.comp phaseCoordinates_bijective.1) (hp.trans hc)
  obtain ⟨f, hf, test⟩ := closed e he
  obtain ⟨q, hq, hn⟩ := ExceptionImage.identifies (valid f hf)
  have step := checkConjugateImages_sound hm hn hs test
  rw [← eq, step, hq, ← coords]
  exact List.mem_map_of_mem hf

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
