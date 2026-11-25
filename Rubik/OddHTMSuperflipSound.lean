module

public import Rubik.OddHTMSuperflipPrefixReplay
import Mathlib.Tactic

/-! Soundness of the recorded prefix pruning and projected reachability checks. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.EdgeEleven

open WordCertificate

private theorem turnType_quarter (a : Fin 3) (t : Fin 18) :
    (turnType t == a.castSucc) = quarterOn (axisAt a) (turnAt t) := by
  fin_cases a <;> fin_cases t <;> decide +kernel

private theorem turnType_half (t : Fin 18) :
    (turnType t == 3) = ((turnAt t).2 == Angle.half) := by
  fin_cases t <;> decide +kernel

private theorem countType_quarter (a : Fin 3) (v : List (Fin 18)) :
    countTurns v a.castSucc = (v.map turnAt).countP (quarterOn (axisAt a)) := by
  rw [countTurns, List.countP_map]
  congr 1
  funext t
  exact turnType_quarter a t

private theorem countType_half (v : List (Fin 18)) :
    countTurns v 3 = (v.map turnAt).countP (fun t => t.2 == Angle.half) := by
  rw [countTurns, List.countP_map]
  congr 1
  funext t
  exact turnType_half t

private theorem applyEdgeWord_append (u v : List (Fin 18)) (i : Fin 24) :
    applyEdgeWord (u ++ v) i = applyEdgeWord v (applyEdgeWord u i) := by
  induction u generalizing i with
  | nil => rfl
  | cons t u ih => exact ih (packedEdgeAt t i)

private theorem applyEdgeWord_injective (w : List (Fin 18)) : Function.Injective (applyEdgeWord w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons t w ih => exact ih.comp (packedEdgeAt_injective t)

private theorem advance_boardOf (t : Fin 18) (p : List (Fin 18)) :
    advance t (boardOf p) = boardOf (p ++ [t]) := by
  apply Vector.ext
  intro i hi
  simp only [advance, boardOf, Vector.getElem_map, Vector.getElem_ofFn, applyEdgeWord_append]
  rfl

private theorem prefixWeight_bound (a : Fin 3) (u v : List (Fin 18)) (h : Fits v)
    (hm : MatchesSuperflip ((u ++ v).map turnAt)) :
    12 ≤ prefixWeight a (boardOf u) + 4 * budgetCount (budget v h) a.castSucc := by
  have hw : MatchesSuperflip (u.map turnAt ++ v.map turnAt) := by
    rwa [List.map_append] at hm
  have he (i : EdgeIndex) : (wordEdgeAction (u.map turnAt)).onSticker (i,0) =
      markerEquiv.symm (applyEdgeWord u (markerEquiv (i,0))) := by
    apply (show Function.LeftInverse edgeCode edgeSticker from edgeCode_sticker).injective
    exact (wordEdgeAction_apply (u.map turnAt) (i,0)).trans (applyEdgeWord_agrees u (i,0)).symm
  have hn := remaining_quarter_count (axisAt a) (u.map turnAt) (v.map turnAt) hw
  simp only [he] at hn
  simpa only [prefixWeight, boardOf, Vector.getElem_ofFn, Fin.eta, budgetCount_eq, countType_quarter]
    using hn

private theorem tripleLabels_lt (g : Fin 4) (i : Fin 8) :
    (tripleLabels g i).1 < (tripleLabels g i).2.1 ∧
      (tripleLabels g i).2.1 < (tripleLabels g i).2.2 :=
  ⟨(selectedTriples_valid g i).1, (selectedTriples_valid g i).2.1⟩

private theorem selectedTriple_members (g : Fin 4) (i : Fin 8) (b : Bool) :
    (selectedTriple g i b).members =
      {markerEquiv ((tripleLabels g i).1, if b then 1 else 0),
        markerEquiv ((tripleLabels g i).2.1, if b then 1 else 0),
        markerEquiv ((tripleLabels g i).2.2, if b then 1 else 0)} := by
  have he (a : EdgeIndex) :
      (markerEquiv (a, if b then 1 else 0)).val = 2 * a.val + b.toNat := by
    change (if b then (1 : EdgeOrientation) else 0).val + 2 * a.val = 2 * a.val + b.toNat
    cases b
    · simp
    · change 1 + 2 * a.val = 2 * a.val + 1
      exact Nat.add_comm _ _
  have hfirst : (selectedTriple g i b).first =
      markerEquiv ((tripleLabels g i).1, if b then 1 else 0) := by
    apply Fin.ext
    rw [he]
    rfl
  have hsecond : (selectedTriple g i b).second =
      markerEquiv ((tripleLabels g i).2.1, if b then 1 else 0) := by
    apply Fin.ext
    rw [he]
    rfl
  have hthird : (selectedTriple g i b).third =
      markerEquiv ((tripleLabels g i).2.2, if b then 1 else 0) := by
    apply Fin.ext
    rw [he]
    rfl
  rw [Triple.members, hfirst, hsecond, hthird]

private theorem projection_boardOf (g : Fin 4) (i : Fin 8) (u : List (Fin 18)) :
    projection g i (boardOf u) = some (applyTripleWord u (selectedTriple g i false)) := by
  let labels := tripleLabels g i
  obtain ⟨hxy, hyz⟩ := tripleLabels_lt g i
  have hi : Function.Injective (fun j : EdgeIndex => applyEdgeWord u (markerEquiv (j,0))) := by
    intro a b h
    exact congrArg Prod.fst (markerEquiv.injective ((applyEdgeWord_injective u) h))
  have h : DistinctTriple
      (applyEdgeWord u (markerEquiv (labels.1,0)))
      (applyEdgeWord u (markerEquiv (labels.2.1,0)))
      (applyEdgeWord u (markerEquiv (labels.2.2,0))) :=
    ⟨hi.ne hxy.ne, hi.ne (hxy.trans hyz).ne, hi.ne hyz.ne⟩
  simp only [projection, boardOf, Vector.getElem_ofFn, Fin.eta]
  rw [dite_eq_left h, Option.some.injEq]
  apply Triple.members_injective
  rw [Triple.sorted_members, applyTripleWord_members, selectedTriple_members]
  simp only [Finset.image_insert, Finset.image_singleton, Bool.false_eq_true, ite_false]

private theorem applyTripleWord_matches (g : Fin 4) (i : Fin 8) (w : List (Fin 18))
    (hw : MatchesSuperflip (w.map turnAt)) :
    applyTripleWord w (selectedTriple g i false) = selectedTriple g i true := by
  have h (j : EdgeIndex) :
      applyEdgeWord w (markerEquiv (j,0)) = markerEquiv (j,1) := by
    apply markerEquiv.symm.injective
    apply (show Function.LeftInverse edgeCode edgeSticker from edgeCode_sticker).injective
    rw [applyEdgeWord_agrees w (j,0), hw (j,0), superflip_edges, markerEquiv.symm_apply_apply]
    rfl
  apply Triple.members_injective
  simp only [applyTripleWord_members, selectedTriple_members, Bool.false_eq_true, ite_false, ite_true,
    Finset.image_insert, Finset.image_singleton, h]

private theorem projected_member (g : Fin 4) (i : Fin 8) (u v : List (Fin 18))
    (h : Fits v) (hm : MatchesSuperflip ((u ++ v).map turnAt)) (hlen : v.length ≤ 7)
    (hroutes : ∀ t k, checkTripleRoute t k = true) (hpackets : ∀ b, checkSmallBudget g b = true) :
    (storedPacket g (budget v h)).testBit
      (RouteWidth * i.val + (applyTripleWord u (selectedTriple g i false)).rank) = true := by
  have he := applyTripleWord_matches g i (u ++ v) hm
  rw [applyTripleWord_append] at he
  exact applyTripleWord_mem_packet g i v _ h hroutes hpackets hlen he

private theorem weightCheck_excludes (hint : Nat) (u v : List (Fin 18)) (h : Fits v)
    (hm : MatchesSuperflip ((u ++ v).map turnAt))
    (hc : weightCheck (boardOf u) (budget v h) hint = true) : False := by
  exact (Nat.not_lt_of_ge (prefixWeight_bound (Fin.ofNat 3 (hint - 1)) u v h hm))
    (of_decide_eq_true hc)

private theorem projectionCheck_excludes (hint : Nat) (u v : List (Fin 18)) (h : Fits v)
    (hm : MatchesSuperflip ((u ++ v).map turnAt)) (hlen : v.length ≤ 7)
    (hroutes : ∀ t k, checkTripleRoute t k = true) (hpackets : ∀ g b, checkSmallBudget g b = true)
    (hc : projectionCheck (boardOf u) (budget v h) hint = true) : False := by
  unfold projectionCheck at hc
  split at hc
  · dsimp only at hc
    rw [projection_boardOf] at hc
    let g := Fin.ofNat 4 ((hint - 4) / 8)
    let row := Fin.ofNat 8 (hint - 4)
    change (!(storedPacket g (budget v h)).testBit
      (RouteWidth * row.val + (applyTripleWord u (selectedTriple g row false)).rank)) = true at hc
    have he := projected_member g row u v h hm hlen hroutes (hpackets g)
    simp only [he, Bool.not_true, Bool.false_eq_true] at hc
  · simp only [Bool.false_eq_true] at hc

private theorem allowed_of_word {last t : Fin 18} {w : List (Fin 18)}
    (h : Fits (t :: w)) (hne : (turnAt last).1 ≠ (turnAt t).1) :
    allowed last t (budget (t :: w) h) = true :=
  decide_eq_true ⟨budget_cons_pos t w h, hne⟩

private theorem replay_excludes (hints : Nat) (fuel depth code : Nat)
    (u v : List (Fin 18)) (last : Fin 18) (h : Fits v)
    (hlen : v.length = fuel + 5)
    (hfaces : (turnAt last :: v.map turnAt).IsChain (fun a b => a.1 ≠ b.1))
    (hm : MatchesSuperflip ((u ++ v).map turnAt))
    (hroutes : ∀ t k, checkTripleRoute t k = true) (hpackets : ∀ g b, checkSmallBudget g b = true)
    (hc : replay hints fuel depth code (boardOf u) last (budget v h) = true) : False := by
  induction fuel generalizing depth code u v last with
  | zero =>
    rw [replay] at hc
    split at hc
    · exact weightCheck_excludes _ _ _ h hm hc
    · exact projectionCheck_excludes _ _ _ h hm (by omega) hroutes hpackets hc
  | succ fuel ih =>
    rw [replay] at hc
    split at hc
    · exact weightCheck_excludes _ _ _ h hm hc
    · split at hc
      · rename_i hsmall
        have hs : v.length ≤ 7 := (budgetSize_eq v h) ▸ hsmall.2
        exact projectionCheck_excludes _ _ _ h hm hs hroutes hpackets hc
      · cases v with
        | nil => simp at hlen
        | cons t v =>
          simp only [List.map_cons, List.isChain_cons_cons] at hfaces
          have ht := List.all_eq_true.mp hc t (List.mem_finRange t)
          rw [ite_eq_left (allowed_of_word h hfaces.1), advance_boardOf, previousBudget_eq] at ht
          exact ih _ _ (u ++ [t]) v t (tail_fits h) (by simp only [List.length_cons] at hlen; omega)
            hfaces.2 (by simpa only [List.append_assoc, List.singleton_append] using hm) ht

private theorem word_codes (w : List Turn) : ∃ v : List (Fin 18), v.map turnAt = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons t w ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_turns t)
    exact ⟨⟨i, turnCount ▸ hi⟩ :: v, by simp [turnAt, hv]⟩

private theorem normalized_fits (v : List (Fin 18))
    (hx : (v.map turnAt).countP (quarterOn .x) = 4)
    (hy : (v.map turnAt).countP (quarterOn .y) = 3)
    (hz : (v.map turnAt).countP (quarterOn .z) = 3)
    (hh : (v.map turnAt).countP (fun t => t.2 == Angle.half) ≤ 1) : Fits v := by
  intro a
  fin_cases a
  · have h := countType_quarter (0 : Fin 3) v
    change countTurns v 0 = (v.map turnAt).countP (quarterOn .x) at h
    exact (h.trans hx).le
  · have h := countType_quarter (1 : Fin 3) v
    change countTurns v 1 = (v.map turnAt).countP (quarterOn .y) at h
    exact (h.trans hy).le
  · have h := countType_quarter (2 : Fin 3) v
    change countTurns v 2 = (v.map turnAt).countP (quarterOn .z) at h
    exact (h.trans hz).le
  · exact (countType_half v).trans_le hh

/-- Checked prefix pruning and projected reachability exclude all matches
of eleven turns or fewer. -/
theorem superflip_no_match_of_replay
    (hroutes : ∀ t k, checkTripleRoute t k = true)
    (hpackets : ∀ g b, checkSmallBudget g b = true)
    (hcheck : ∀ h t₁ t₂, checkSecond h t₁ t₂ = true)
    {w : List Turn} (hlen : w.length ≤ 11) (hm : MatchesSuperflip w) : False := by
  obtain ⟨v, _, hv, hfaces, hx, hy, hz, hh⟩ := exists_normalized_superflip hlen hm
  obtain ⟨codes, rfl⟩ := word_codes v
  change (List.map turnAt (0 :: codes)).countP (quarterOn .x) = 4 at hx
  change (List.map turnAt (0 :: codes)).countP (quarterOn .y) = 3 at hy
  change (List.map turnAt (0 :: codes)).countP (quarterOn .z) = 3 at hz
  change (List.map turnAt (0 :: codes)).countP (fun t => t.2 == Angle.half) ≤ 1 at hh
  have fitFull := normalized_fits (0 :: codes) hx hy hz hh
  have fitCodes := tail_fits fitFull
  have htype : turnType 0 = 0 := by decide
  have ax := (countType_quarter (0 : Fin 3) (0 :: codes)).trans hx
  have ay := (countType_quarter (1 : Fin 3) (0 :: codes)).trans hy
  have az := (countType_quarter (2 : Fin 3) (0 :: codes)).trans hz
  have ah := (countType_half (0 :: codes)).trans_le hh
  change countTurns (0 :: codes) 0 = 4 at ax
  change countTurns (0 :: codes) 1 = 3 at ay
  change countTurns (0 :: codes) 2 = 3 at az
  rw [countTurns_cons, htype] at ax ay az ah
  have cx : countTurns codes 0 = 3 := by simpa using ax
  have cy : countTurns codes 1 = 3 := by simpa using ay
  have cz : countTurns codes 2 = 3 := by simpa using az
  have ch : countTurns codes 3 ≤ 1 := by simpa using ah
  let half : Fin 2 := ⟨countTurns codes 3, by omega⟩
  have hl : codes.length = 9 + half.val := by
    rw [← countTurns_length, cx, cy, cz]
  have hb : startingBudget half = budget codes fitCodes := by
    apply Fin.ext
    simp only [startingBudget, budget, budgetCode, cx, cy, cz, half]
  cases codes with
  | nil => simp at hl; omega
  | cons t₁ codes =>
    cases codes with
    | nil => simp at hl; omega
    | cons t₂ rest =>
      change (turnAt 0 :: turnAt t₁ :: turnAt t₂ :: rest.map turnAt).IsChain
        (fun a b => a.1 ≠ b.1) at hfaces
      simp only [List.isChain_cons_cons] at hfaces
      have h₁ := allowed_of_word fitCodes hfaces.1
      have fitSecond := tail_fits fitCodes
      have h₂ := allowed_of_word fitSecond hfaces.2.1
      have hc := hcheck half t₁ t₂
      rw [checkSecond, hb, ite_eq_left h₁, previousBudget_eq, ite_eq_left h₂, previousBudget_eq,
        advance_boardOf, advance_boardOf] at hc
      have hstart : turnAt 0 = firstTurn := rfl
      have hword : MatchesSuperflip (([0, t₁, t₂] ++ rest).map turnAt) := by
        change MatchesSuperflip (turnAt 0 :: turnAt t₁ :: turnAt t₂ :: rest.map turnAt)
        rwa [hstart]
      exact replay_excludes _ _ _ _ [0, t₁, t₂] rest t₂ (tail_fits fitSecond)
        (by simp only [List.length_cons] at hl; omega) hfaces.2.2 hword hroutes hpackets hc

end Rubik.Cube.Odd.HTM.EdgeEleven
