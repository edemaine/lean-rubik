module

public import Rubik.OddHTMDiameterOrbit
public import Rubik.OddHTMSymmetry
import Mathlib.Tactic

/-! Relate the packed projection symmetries to the cube action. The companion
map swaps the two stickers of an edge and cycles the three stickers of a
corner. Its commutation with turns lets a single sticker track each piece. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit

open WordCertificate

/-- The sixteen symmetries that preserve the four edge cubies in the middle belt. -/
@[expose] def symmetryIndices : Vector (Fin 48) 16 := #v[26, 8, 5, 24, 2, 32, 29, 0, 11, 25, 27, 14, 35, 1, 3, 38]

private def companionCode : Nat := 0xd33d70cb1bafaedb29a2a9a79258a385e81f71b7596975984d551148f40d38c28b2091c5183102040

@[expose] def symmetry (s : Fin 16) : PositionPerm :=
  symmetries[symmetryIndices[s.val].val]'(by rw [symmetries_size.2]; exact symmetryIndices[s.val].isLt)

theorem symmetry_mem (s : Fin 16) : symmetry s ∈ symmetries := List.getElem_mem _

private def mate (i : Fin 54) : Fin 54 := imageAt companionCode i

private def adjusted (s : Fin 16) (i : Fin 54) : Fin 54 :=
  if s.val < 8 then i else mate i

@[expose] def cornerMarks : List (Fin 54) := [20, 23, 28, 31, 41, 44, 49, 52]

private def companion (i : Fin 54) (k : Fin 3) : Fin 54 :=
  if k.val = 0 then i else if k.val = 1 then mate i else mate (mate i)

private def moveCheck (t : Fin 18) : Bool :=
  (List.finRange 54).all fun i =>
    (moveImages t)[(mate i).val] == mate (moveImages t)[i.val]

set_option maxRecDepth 8192 in
private theorem moveChecked (t : Fin 18) : moveCheck t = true := by
  fin_cases t <;> decide +kernel

private theorem move_mate (t : Fin 18) (i : Fin 54) :
    (moveImages t)[(mate i).val] = mate (moveImages t)[i.val] :=
  beq_iff_eq.mp (List.all_eq_true.mp (moveChecked t) i (List.mem_finRange i))

private theorem images_mate (w : List (Fin 18)) (i : Fin 54) :
    (wordImages w)[(mate i).val] = mate (wordImages w)[i.val] := by
  induction w generalizing i with
  | nil => simp only [wordImages, identity, Vector.getElem_ofFn, Fin.eta, id]
  | cons t w ih =>
    simp only [wordImages, WordCertificate.compose, Vector.getElem_ofFn]
    exact (congrArg (fun j : Fin 54 => (wordImages w)[j.val]) (move_mate t i)).trans
      (ih (moveImages t)[i.val])

local instance : DecidableEq (Slot 0) := fun a b =>
  if h : (a == b) = true then isTrue (beq_iff_eq.mp h)
  else isFalse (fun he => h (beq_iff_eq.mpr he))

private theorem stickerIndex_injective : Function.Injective stickerAt := by
  have hn : ((List.finRange 54).map (fun i => (stickerAt i).val)).Nodup := by decide +kernel
  intro i j h
  exact List.inj_on_of_nodup_map hn (List.mem_finRange i) (List.mem_finRange j) (congrArg Subtype.val h)

private theorem word_mate (w : List (Fin 18)) {i j : Fin 54}
    (h : eval action (w.map turnAt) (stickerAt i) = stickerAt j) :
    eval action (w.map turnAt) (stickerAt (mate i)) = stickerAt (mate j) := by
  have himage : (wordImages w)[i.val] = j :=
    stickerIndex_injective ((word_matches w i).trans h)
  rw [← word_matches w, images_mate, himage]

private theorem word_adjusted (w : List (Fin 18)) (s : Fin 16) {i j : Fin 54}
    (h : eval action (w.map turnAt) (stickerAt i) = stickerAt j) :
    eval action (w.map turnAt) (stickerAt (adjusted s i)) = stickerAt (adjusted s j) := by
  unfold adjusted
  split
  · exact h
  · exact word_mate w h

private def sourceCheck (s : Fin 16) : Bool :=
  (List.finRange 4).all fun i =>
    (symmetry s (stickerAt (adjusted s (pivot (source s i))))).val == (stickerAt (pivot i)).val

private def targetCheck (s : Fin 16) : Bool :=
  (List.finRange 24).all fun i =>
    (symmetry s (stickerAt (adjusted s (edge i)))).val == (stickerAt (edge (target s i))).val

private def cornerCheck (s : Fin 16) : Bool :=
  cornerMarks.all fun i => cornerMarks.any fun j => (List.finRange 3).any fun k =>
    ((symmetry s)⁻¹ (stickerAt i)).val == (stickerAt (companion j k)).val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem geometryChecked (s : Fin 16) :
    (sourceCheck s && targetCheck s && cornerCheck s) = true := by
  fin_cases s <;> decide +kernel

theorem rotatedImage (w : List (Fin 18)) (s : Fin 16) (images : Fin 4 → Fin 24)
    (h : ∀ i, eval action (w.map turnAt) (stickerAt (pivot i)) = stickerAt (edge (images i)))
    (i : Fin 4) :
    (symmetry s * eval action (w.map turnAt) * (symmetry s)⁻¹) (stickerAt (pivot i)) =
      stickerAt (edge (target s (images (source s i)))) := by
  have hc := geometryChecked s
  simp only [Bool.and_eq_true] at hc
  have hs := Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp hc.1.1 i (List.mem_finRange i)))
  have hp : (symmetry s)⁻¹ (stickerAt (pivot i)) =
      stickerAt (adjusted s (pivot (source s i))) := by
    apply (symmetry s).injective
    change symmetry s ((symmetry s).symm (stickerAt (pivot i))) = _
    rw [Equiv.apply_symm_apply]
    exact hs.symm
  simp only [Equiv.Perm.mul_apply, hp, word_adjusted w s (h (source s i))]
  exact Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp hc.1.2 _ (List.mem_finRange _)))

theorem rotatedCornerFixed (w : List (Fin 18)) (s : Fin 16)
    (h : ∀ i ∈ cornerMarks, eval action (w.map turnAt) (stickerAt i) = stickerAt i)
    {i : Fin 54} (hi : i ∈ cornerMarks) :
    (symmetry s * eval action (w.map turnAt) * (symmetry s)⁻¹) (stickerAt i) = stickerAt i := by
  have hc := geometryChecked s
  simp only [Bool.and_eq_true] at hc
  obtain ⟨j, hj, hk⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc.2 i hi)
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hk
  have he := Subtype.ext (beq_iff_eq.mp hk)
  have hf : eval action (w.map turnAt) (stickerAt (companion j k)) =
      stickerAt (companion j k) := by
    fin_cases k
    · exact h j hj
    · exact word_mate w (h j hj)
    · exact word_mate w (word_mate w (h j hj))
  simp only [Equiv.Perm.mul_apply, he, hf]
  rw [← he]
  exact (symmetry s).apply_symm_apply _

end Rubik.Cube.Odd.HTM.DiameterOrbit
