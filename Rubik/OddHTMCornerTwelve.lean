module

public import Rubik.OddHTMCornerTwelveSound
import Rubik.OddHTMCornerTwelveChecks
import Rubik.OddHTMCornerTwelveGeometry
import Mathlib.Tactic

/-! A setup brings the reference sticker home. For a two-turn setup whose inverse
corner state falls outside the ten-turn layer, the certificate supplies another
two-turn setup that brings the inverse state into that layer. -/

namespace Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup

open Checks WordCertificate

/-- The corners of every face-turn scramble can be solved in twelve turns. -/
public theorem corner_solve_twelve
    (w : List Turn) :
    ∃ word : List Turn, word.length ≤ 12 ∧
      ∀ e : CornerSticker, eval action (w ++ word) (cornerSticker e) = cornerSticker e := by
  obtain ⟨i, hi⟩ := marker_surjective ((wordCornerAction w).onSticker (0, 0))
  have hg := geometryChecked i
  simp only [checkGeometry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hg
  let p := plans[i.val]
  have hb : p.base.length ≤ 2 := hg.1.1
  let base := p.base.map turnAt
  let a := cornerOccupants (w ++ base)
  have ha : Anchored a := anchored_after_setup w base hi.symm hg.1.2
  by_cases hshort : p.base.length ≤ 1
  · obtain ⟨v, hv, he⟩ := word_of_layer 11 (by decide) a ha (full_layer_bit _ _)
    exact ⟨base ++ v, by simp only [base, List.length_append, List.length_map]; omega,
      solves_from_occupants w base v he⟩
  let k := denseKey (encode a)
  cases hk : seen k with
  | true =>
    obtain ⟨v, hv, he⟩ := word_of_layer 10 (by decide) a ha hk
    exact ⟨base ++ v, by simp only [base, List.length_append, List.length_map]; omega,
      solves_from_occupants w base v he⟩
  | false =>
    have hhole := in_holes hk
    have hc := alternativesChecked i (rowBlock k.1)
    have hn : ¬ (plans[i.val]).base.length ≤ 1 := hshort
    simp only [checkAlternatives, ite_eq_right hn] at hc
    obtain ⟨alt, hm, hs⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp hc (rowOffset k.1, k.2) hhole)
    rw [rowIndex] at hs
    have hplan := hg.2 alt hm
    have hmLen : alt.setup.length ≤ 2 := hplan.1.1
    let setup := alt.setup.map turnAt
    have hcorr : wordCornerAction (alt.correction.map anchorTurn) =
        wordCornerAction (undo inverseTurn setup ++ base) := by
      apply action_eq_of_markers
      intro j
      exact hplan.2 j (List.mem_finRange j)
    have hshift := shift_eq a ha alt.correction
    change shift k alt.correction = _ at hshift
    rw [hshift, ← shifted_occupants w base setup _ hcorr] at hs
    obtain ⟨v, hv, he⟩ := word_of_layer 10 (by decide) _
      (anchored_after_setup w setup hi.symm hplan.1.2) hs
    exact ⟨setup ++ v, by simp only [setup, List.length_append, List.length_map]; omega,
      solves_from_occupants w setup v he⟩

end Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup
