module

public import Rubik.OddHTMKernelCubeOrder
public import Rubik.OddHTMPackedWordCertificate
import Rubik.OddHTMVerify

/-! Replay a recorded solution only at the stickers needed to detect a solved cube. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

def PackedWord.checkMarker (data : PackedWord) (i : Fin 54) : Bool :=
  applyPackedWord data.turnCount data.turnCodes (data.image i) == i

def PackedWord.checkMarkers (data : PackedWord) (budget : Nat) : Bool :=
  decide (data.turnCount ≤ budget) &&
    (((List.finRange 7).all fun i => data.checkMarker (cornerAddress (i.castSucc, 0))) &&
      ((List.finRange 11).all fun i => data.checkMarker (edgeAddress (i.castSucc, 0))))

theorem PackedWord.checkMarkers_sound {data : PackedWord} {budget : Nat}
    (h : data.checkMarkers budget = true) {p : PositionPerm} (hp : Matches data.images p)
    (hreach : p ∈ cubeGroup) : SolvedBy budget p := by
  let w := data.word.map turnAt
  let q := eval action w * p
  have hq : q ∈ cubeGroup := cubeGroup.mul_mem (word_mem_cubeGroup w) hreach
  have hfixed (i : Fin 54) (hi : data.checkMarker i = true) : q (stickerAt i) = stickerAt i := by
    have hp' : stickerAt (data.image i) = p (stickerAt i) := by
      simpa only [PackedWord.images, Vector.getElem_ofFn, Fin.eta] using hp i
    have hword := word_matches data.word (data.image i)
    have hpacked := congrArg stickerAt (applyPackedWord_eq data.turnCount data.turnCodes (data.image i))
    have hdone : applyPackedWord data.turnCount data.turnCodes (data.image i) = i :=
      beq_iff_eq.mp hi
    change (eval action w) (p (stickerAt i)) = stickerAt i
    rw [← hp']
    exact hword.symm.trans (hpacked.symm.trans (congrArg stickerAt hdone))
  obtain ⟨hlen, hmarkers⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc, he⟩ := Bool.and_eq_true_iff.mp hmarkers
  refine ⟨w, ?_, reachable_eq_one_of_markers hq ?_ ?_⟩
  · simpa only [w, PackedWord.word, List.length_map, decodeWord_length] using of_decide_eq_true hlen
  · intro i
    simpa only [cornerAddress_agrees] using hfixed (cornerAddress (i.castSucc, 0))
      (List.all_eq_true.mp hc i (List.mem_finRange i))
  · intro i
    simpa only [edgeAddress_agrees] using hfixed (edgeAddress (i.castSucc, 0))
      (List.all_eq_true.mp he i (List.mem_finRange i))

end Rubik.Cube.Odd.HTM.WordCertificate
