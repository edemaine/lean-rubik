module

public import Rubik.OddHTMCornerElevenCore
public import Rubik.OddHTMCornerTwelveSound
import Mathlib.Tactic

/-! Interpret the packed coverage checks as solutions of the corner action. -/

public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.Eleven

open Checks Network ShortSetup WordCertificate

private theorem pulled_sound {b : Fin 70} {r : RoutedSetup} (hr : checkRoute r = true)
    (j : Fin 72) (q : Fin 729) (h : (pulled b r).testBit (1024 * j.val + q.val) = true) :
    let key := shift (rowEquiv (b, j), q) r.alternative.correction
    (rowAt (restLayer r.alternative) key.1).testBit key.2.val = true := by
  obtain ⟨hv, ht⟩ := Bool.and_eq_true_iff.mp hr
  have hstages (s : BitRouteStage) (hs : s ∈ r.routing) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp hv s hs)
  have hq := beq_iff_eq.mp (List.all_eq_true.mp ht q (List.mem_finRange q))
  dsimp only [pulled] at h
  rw [applyRowsRoute_testBit 1024 72 r.routing
    (fun s hs => (hstages s hs).1) (fun s hs => of_decide_eq_true (hstages s hs).2)
    _ _ _ j.isLt (q.isLt.trans (by decide)), hq,
    packet_testBit _ j ((twistAfter q r.alternative.correction).isLt.trans (by decide))] at h
  dsimp only
  rw [shift_components]
  exact h

private theorem pointMask_sound (xs : List Nat) (j : Fin 72) (q : Fin 729)
    (h : (pointMask xs).testBit (1024 * j.val + q.val) = true) :
    ∃ n ∈ xs, pointRow n = j ∧ pointTwist n = q := by
  rcases (foldl_or_testBit _ _ _ _).mp h with hzero | ⟨n, hn, hbit⟩
  · simp at hzero
  · simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at hbit
    have he := of_decide_eq_true hbit
    have hj : pointRow n = j := by
      apply Fin.ext
      have := (pointTwist n).isLt
      have := q.isLt
      omega
    have hq : pointTwist n = q := by
      apply Fin.ext
      rw [hj] at he
      omega
    exact ⟨n, hn, hj, hq⟩

private theorem pointChoice_mem {p : Plan} {n : Nat} {a : Alternative}
    (h : pointChoice p n = some a) : a ∈ p.individual.toList := by
  apply List.mem_of_getElem?
  simpa [pointChoice] using h

private theorem block_sound (i : Fin 24) (p : Plan) (hp : checkPlan i p = true)
    (b : Fin 70) (hc : checkBlock p b = true) (j : Fin 72) (q : Fin 729) :
    ∃ a : Alternative, checkSetup i p a = true ∧
      let key := shift (rowEquiv (b, j), q) a.correction
      (rowAt (restLayer a) key.1).testBit key.2.val = true := by
  simp only [checkPlan, Bool.and_eq_true] at hp
  simp only [checkBlock, Bool.and_eq_true] at hc
  obtain ⟨⟨_, hr⟩, ha⟩ := hp
  obtain ⟨hpoints, hcover⟩ := hc
  have hfull := full_layer_bit (rowEquiv (b, j)) q
  rw [rowAt_testBit _ b j (q.isLt.trans (by decide))] at hfull
  have hbits := (congrArg (fun x : Nat => x.testBit (1024 * j.val + q.val))
    (beq_iff_eq.mp hcover)).trans hfull
  rcases (foldl_or_testBit _ _ _ _).mp hbits with hpoint | ⟨r, hm, hroute⟩
  · obtain ⟨n, hn, hj, hq⟩ := pointMask_sound _ j q hpoint
    have hgood := List.all_eq_true.mp hpoints n hn
    cases he : pointChoice p n with
    | none => simp [checkPoint, he] at hgood
    | some a =>
      have hsetup := List.all_eq_true.mp ha a (pointChoice_mem he)
      exact ⟨a, hsetup, by simpa [checkPoint, he, hj, hq] using hgood⟩
  · obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hr r hm)
    exact ⟨r.alternative, hs, pulled_sound ht j q hroute⟩

/-- Checked coverage for every marker and block gives an eleven-turn corner solution. -/
theorem solve_of_checks (plans : Fin 24 → Plan)
    (geometry : ∀ i, checkPlan i (plans i) = true)
    (coverage : ∀ i b, checkBlock (plans i) b = true) (w : List Turn) :
    ∃ word : List Turn, word.length ≤ 11 ∧
      ∀ e : CornerSticker, eval action (w ++ word) (cornerSticker e) = cornerSticker e := by
  obtain ⟨i, hi⟩ := marker_surjective ((wordCornerAction w).onSticker (0, 0))
  let p := plans i
  let base := p.baseline.map turnAt
  let occupants := cornerOccupants (w ++ base)
  have hp := geometry i
  have hbase := hp
  simp only [checkPlan, Bool.and_eq_true] at hbase
  have hb : (wordCornerAction base).onSticker (marker i) = (0, 0) :=
    setup_matches (beq_iff_eq.mp hbase.1.1)
  have ha : Anchored occupants := anchored_after_setup w base hi.symm hb
  let key := denseKey (encode occupants)
  obtain ⟨⟨b, j⟩, hj⟩ := rowEquiv.surjective key.1
  obtain ⟨alt, hsetup, hbits⟩ := block_sound i p hp b (coverage i b) j key.2
  have hkey : (rowEquiv (b, j), key.2) = key := Prod.ext hj rfl
  rw [hkey] at hbits
  simp only [checkSetup, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsetup
  obtain ⟨⟨hlen, hmarker⟩, hrelative⟩ := hsetup
  let setup := alt.setup.map turnAt
  let a := cornerOccupants (w ++ setup)
  have hshift := shift_eq occupants ha alt.correction
  change shift key alt.correction = _ at hshift
  rw [hshift, ← shifted_occupants w base setup _ (relative_of_check hrelative)] at hbits
  have hanchored : Anchored a := anchored_after_setup w setup hi.symm
    (setup_matches hmarker)
  obtain ⟨v, hv, hword⟩ := word_of_layer (11 - alt.setup.length) (by omega) a hanchored hbits
  have hmap : setup.length = alt.setup.length := List.length_map _
  exact ⟨setup ++ v, by simp only [List.length_append]; omega,
    solves_from_occupants w setup v hword⟩

end Rubik.Cube.Odd.HTM.CornerAnchor.Eleven
