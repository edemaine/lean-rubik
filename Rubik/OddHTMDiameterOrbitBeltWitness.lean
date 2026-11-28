module

public import Rubik.OddHTMDiameterOrbitBeltGeometry
import Rubik.OddHTMVerify
import Mathlib.Tactic

/-! Check the exact edge positions left by the three projection attempts. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit.Belts

open WordCertificate
open DiameterJoint (Reply)

def expectedImage (t : CertificateIndex) (e : EdgeIndex) : EdgeSticker :=
  let mark := beltOf e
  projectedEdge mark.1 (certProjection mark.1 t) mark.2

def certOdd (t : CertificateIndex) : Bool := (certRecord t).testBit 21

def certLength (t : CertificateIndex) : Nat :=
  field (certRecord t >>> 22) 6 0

def certPayload (t : CertificateIndex) : Nat := certRecord t >>> 28

def certSwaps (t : CertificateIndex) : List (EdgeIndex × EdgeIndex) :=
  (List.range (certLength t)).map fun i =>
    (Fin.ofNat 12 (field (certPayload t) 4 (2 * i)),
      Fin.ofNat 12 (field (certPayload t) 4 (2 * i + 1)))

def checkOdd (t : CertificateIndex) : Bool :=
  let swaps := certSwaps t
  (swaps.length % 2 == 1) &&
    (swaps.all fun s => s.1 != s.2) &&
    (List.finRange 12).all fun e => swapProduct swaps e == (expectedImage t e).1

def certReply (t : CertificateIndex) : Reply := ⟨certLength t, certPayload t⟩

def checkReply (t : CertificateIndex) : Bool :=
  let reply := certReply t
  decide (reply.turnCount ≤ 23) &&
    cornerMarks.all (fun k => reply.image k == k) &&
    (List.finRange 12).all fun e => reply.image (edgeAddress (e, 0)) == edgeAddress (expectedImage t e)

def checkWitness (i : CertificateIndex) : Bool :=
  if certOdd i then checkOdd i else checkReply i

private theorem agree_of_markers {p q : PositionPerm} (hp : p ∈ cubeGroup) (hq : q ∈ cubeGroup)
    (hc : ∀ i : CornerIndex, p (cornerSticker (i, 0)) = q (cornerSticker (i, 0)))
    (he : ∀ i : EdgeIndex, p (edgeSticker (i, 0)) = q (edgeSticker (i, 0))) : p = q := by
  have h := reachable_eq_one_of_markers (cubeGroup.mul_mem (cubeGroup.inv_mem hq) hp)
    (fun i => by
      rw [Equiv.Perm.mul_apply, hc]
      exact q.symm_apply_apply _)
    (fun i => by
      rw [Equiv.Perm.mul_apply, he]
      exact q.symm_apply_apply _)
  calc
    p = q * (q⁻¹ * p) := by group
    _ = q := by rw [h, mul_one]

private theorem even_of_corners {p : PositionPerm} (model : CubieModel p)
    (hc : ∀ i ∈ cornerMarks, p (stickerAt i) = stickerAt i) :
    Equiv.Perm.sign model.edge.piece = 1 := by
  have hcorn := fixes_corner_stickers model hc
  have hid : model.corner.piece = 1 := by
    apply Equiv.ext
    intro i
    have he := (model.corner_agrees (i, 0)).trans (hcorn (i, 0))
    exact congrArg Prod.fst (cornerSticker_injective he)
  rw [← model.sign_eq, hid, map_one]

/-- Check a direct solution, or use the odd sign to rule out this row. -/
theorem solve_of_witness {p : PositionPerm} (hp : p ∈ cubeGroup) (model : CubieModel p)
    {t : CertificateIndex} (h : checkWitness t = true)
    (hc : ∀ i ∈ cornerMarks, p (stickerAt i) = stickerAt i)
    (he : ∀ e : EdgeIndex, model.edge.onSticker (e, 0) = expectedImage t e) : SolvedBy 23 p := by
  by_cases hodd : certOdd t = true
  · rw [checkWitness, ite_eq_left hodd] at h
    simp only [checkOdd, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne] at h
    have heq : swapProduct (certSwaps t) = model.edge.piece := by
      apply Equiv.ext
      intro e
      exact (h.2 e (List.mem_finRange e)).trans (congrArg Prod.fst (he e)).symm
    have hparity : Odd (certSwaps t).length := Nat.odd_iff.mpr h.1.1
    have hsign := sign_swapProduct (certSwaps t) h.1.2
    rw [heq, even_of_corners model hc, hparity.neg_one_pow] at hsign
    exact False.elim ((by decide : (1 : ℤˣ) ≠ -1) hsign)
  · let reply := certReply t
    rw [checkWitness, ite_eq_right hodd] at h
    simp only [checkReply, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
    let w := reply.word.map turnAt
    have hword (i : Fin 54) : stickerAt (reply.image i) = eval action w (stickerAt i) := by
      change stickerAt (applyPackedWord reply.turnCount reply.turnCodes i) = _
      rw [applyPackedWord_eq]
      exact word_matches reply.word i
    have hcorner : ∀ i ∈ cornerMarks, eval action w (stickerAt i) = stickerAt i := by
      intro i hi
      rw [← hword]
      exact congrArg stickerAt (h.1.2 i hi)
    obtain ⟨qmodel⟩ := cubeGroup_cubies (word_mem_cubeGroup w)
    have hcf := fixes_corner_stickers qmodel hcorner
    have hcp := fixes_corner_stickers model hc
    have hq : p = eval action w := by
      apply agree_of_markers hp (word_mem_cubeGroup w)
      · intro i
        exact (hcp (i, 0)).trans (hcf (i, 0)).symm
      · intro e
        rw [← model.edge_agrees, he, ← edgeAddress_agrees (e, 0), ← hword]
        exact (edgeAddress_agrees _).symm.trans
          (congrArg stickerAt (h.2 e (List.mem_finRange e))).symm
    have hw : w.length ≤ 23 := by
      simpa only [w, Reply.word, List.length_map, decodeWord_length, reply] using h.1.1
    have hinv : SolvedBy 23 p⁻¹ := ⟨w, hw, by rw [← hq, mul_inv_cancel]⟩
    simpa only [inv_inv] using solvedBy_inverse hinv

end Rubik.Cube.Odd.HTM.DiameterOrbit.Belts
