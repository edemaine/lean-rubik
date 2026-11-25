module

public import Rubik.OddHTMRoutedPhaseSavedLanes
import Mathlib.Tactic

/-! A recorded lane needs only the predecessor moves that contribute
positions to it. Other moves can be omitted from that lane's replay. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

private def contribution (m : Fin 24) (source : RowPull × SavedLanes) : Nat :=
  let lane := savedLane source.2 (source.1.middle m)
  if lane = 0 then 0 else applyLaneRoute source.1.edge lane % 2 ^ 20160

private theorem fold_hit (m : Fin 24) (edge initial : Nat) (sources : List (RowPull × SavedLanes)) :
    (sources.foldl (fun bits source => bits ||| contribution m source) initial).testBit edge = true ↔
      initial.testBit edge = true ∨ ∃ s ∈ sources, (contribution m s).testBit edge = true := by
  induction sources generalizing initial with
  | nil => simp
  | cons source rest ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true]
    simp only [List.mem_cons]
    aesop

private theorem gather_mono {m : Fin 24} {edge : Nat} {prior : SavedLanes}
    {small large : List (RowPull × SavedLanes)} (subset : ∀ s ∈ small, s ∈ large)
    (h : (gatherSavedLane m prior small).testBit edge = true) :
    (gatherSavedLane m prior large).testBit edge = true := by
  change (small.foldl (fun bits s => bits ||| contribution m s) (savedLane prior m)).testBit
    edge = true at h
  change (large.foldl (fun bits s => bits ||| contribution m s) (savedLane prior m)).testBit
    edge = true
  rw [fold_hit] at h ⊢
  rcases h with h | ⟨s, hs, he⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, subset s hs, he⟩

def SavedLaneRow.checkSelected (r : SavedLaneRow) (active : Nat)
    (prior : Fin 40320 → SavedLanes) : Bool :=
  r.asIndexed.checkPredecessors &&
    (List.finRange 24).all fun m =>
      let want := savedLane r.lanes m
      if want = 0 then true else
        let selected := r.predecessors.filter fun (t, _) => active.testBit (10 * m.val + t.val)
        let sources := selected.map fun (t, c) => (recordedMoves[t.val].pull, prior c)
        (want &&& gatherSavedLane m (prior r.corner) sources) == want

theorem SavedLaneRow.check_of_selected {r : SavedLaneRow} {active : Nat}
    {prior : Fin 40320 → SavedLanes} (checked : r.checkSelected active prior = true) :
    r.check prior = true := by
  obtain ⟨moves, lanes⟩ := Bool.and_eq_true_iff.mp checked
  apply Bool.and_eq_true_iff.mpr
  refine ⟨moves, List.all_eq_true.mpr ?_⟩
  intro m hm
  let want := savedLane r.lanes m
  let route (step : Fin 10 × Fin 40320) := (recordedMoves[step.1.val].pull, prior step.2)
  let selected := r.predecessors.filter fun (t, _) => active.testBit (10 * m.val + t.val)
  change (if want = 0 then true else
    (want &&& gatherSavedLane m (prior r.corner) (r.predecessors.map route)) == want) = true
  by_cases hzero : want = 0
  · simp only [hzero, ite_true]
  have lane := List.all_eq_true.mp lanes m hm
  change (if want = 0 then true else
    (want &&& gatherSavedLane m (prior r.corner) (selected.map route)) == want) = true at lane
  simp only [hzero, ite_false] at lane ⊢
  have smaller : ∀ s ∈ selected.map route, s ∈ r.predecessors.map route := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map.mpr ⟨t, List.mem_of_mem_filter ht, rfl⟩
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro e
  rw [Nat.testBit_and]
  cases bit : want.testBit e
  · rfl
  · have found := congrArg (fun n : Nat => n.testBit e) (beq_iff_eq.mp lane)
    rw [Nat.testBit_and, bit, Bool.true_and] at found
    rw [Bool.true_and, gather_mono smaller found]

theorem savedLaneLayer_selected_sound {rows : List (SavedLaneRow × Nat)} {radius : Nat}
    {prior : Fin 40320 → SavedLanes}
    (hp : ∀ c, RowSound radius c (packSavedLanes (prior c)))
    (checked : rows.all (fun (r, mask) => r.checkSelected mask prior) = true)
    (c : Fin 40320) :
    RowSound (radius + 1) c (packSavedLanes (savedLaneLayer (rows.map Prod.fst) c)) := by
  apply savedLaneLayer_sound hp _ c
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨⟨row, active⟩, hm, rfl⟩ := List.mem_map.mp hr
  exact SavedLaneRow.check_of_selected (List.all_eq_true.mp checked (row, active) hm)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
