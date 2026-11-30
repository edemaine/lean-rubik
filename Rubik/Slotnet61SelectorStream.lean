module

public import Rubik.Slotnet61SelectorDepth
import Mathlib.Tactic

/-! Identify the generated selector stream with the core's header schedule. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.SelectorDepth

open GeometryEnumeration IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters

noncomputable def wordsAt {m d : ℕ} (hd : d ≤ m) (u W raw table origin : ℕ)
    (rank : EvenWires ≃ Fin letters) (j : Fin m) : List ℕ :=
  let xs := incidences hd u W j
  let p := SelectorCandidate.parameters m raw table origin j.val 0 (xs.length * letters)
  records p u (columnRanks rank) xs

theorem incidence_terms {m d : ℕ} (hd : d ≤ m) {u W : ℕ} (hW : 0 < W)
    (rank : EvenWires ≃ Fin letters) (j : Fin m) :
    (incidences hd u W j).length * letters = termCount (gridSelection u W (activeDepths m d)) j := by
  rw [← trials_length hd u hW j rank, trials_eq_incidences]
  simp only [List.length_flatMap, List.length_map, SelectorCandidate.columnRanks_length]
  simp [Nat.mul_comm]

theorem wordsAt_length {m d : ℕ} (hd : d ≤ m) (u W raw table origin : ℕ)
    (rank : EvenWires ≃ Fin letters) (j : Fin m) :
    (wordsAt hd u W raw table origin rank j).length =
      25 * letters ^ 2 * (incidences hd u W j).length := by
  unfold wordsAt
  rw [records_length, SelectorCandidate.columnRanks_length]
  ring

private theorem range_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp only [List.getElem_range, List.getElem_map, List.getElem_finRange, Fin.val_cast]

private theorem flatten_finRange {α β : Type} (f : List α) (g : α → List β) :
    (List.finRange f.length).flatMap (fun i => g (f.get i)) = (f.map g).flatten := by
  rw [List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp only [List.getElem_map, List.getElem_finRange, List.get_eq_getElem, Fin.val_cast]

/-- All candidate headers for this depth are byte-for-byte in solver order. -/
theorem wordsAt_eq {m d u W raw table origin : ℕ} (hd : d ≤ m) (hW : 0 < W)
    (rank : EvenWires ≃ Fin letters) (j : Fin m) :
    let bs := gridSelection u W (activeDepths m d)
    wordsAt hd u W raw table origin rank j =
      (List.finRange letters).flatMap (fun i => (List.finRange (termCount bs j)).flatMap fun k =>
        (SelectorInit.fields u raw table origin rank ⟨j, i, k⟩).map Prod.snd) := by
  intro bs
  unfold wordsAt records
  rw [range_finRange, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  let ranks := columnRanks rank
  let xs := incidences hd u W j
  let rs := trials hd u W j ranks
  let ws := trialDescriptors raw table origin j i rs (fun s h => weight (11440 * u) h (substripLimit s u))
  have ht : rs.length = termCount bs j := trials_length hd u hW j rank
  have hl : xs.length * letters = rs.length := (incidence_terms hd (u := u) hW rank j).trans ht.symm
  have hword : SelectorCandidate.records (SelectorCandidate.parameters m raw table origin j.val i.val rs.length)
      u ranks xs = ws.flatten := SelectorCandidate.records_eq_trials hd rank j i
  change SelectorCandidate.records (SelectorCandidate.parameters m raw table origin j.val i.val
    (xs.length * letters)) u ranks xs = _
  rw [hl, hword]
  have hw : ws.length = termCount bs j := (trialDescriptors_length ..).trans ht
  have hw' : (List.finRange ws.length).flatMap (fun k => ws.get k) = ws.flatten := by
    simpa only [List.map_id, id] using flatten_finRange ws id
  rw [← hw']
  have he : ∀ j' : Fin (termCount bs j), ws.get (j'.cast hw.symm) =
      (SelectorInit.fields u raw table origin rank ⟨j, i, j'⟩).map Prod.snd := by
    intro k
    exact trialDescriptors_get hd hW rank ⟨j, i, k⟩
  unfold List.flatMap
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, hw]
  · intro k ha hb
    have hk : k < termCount bs j := by simpa only [List.length_map, List.length_finRange] using hb
    simp only [List.getElem_map, List.getElem_finRange]
    exact he ⟨k, hk⟩

theorem full_stream_eq {m d u W raw table origin : ℕ} (hd : d ≤ m) (hW : 0 < W)
    (rank : EvenWires ≃ Fin letters) :
    let bs := gridSelection u W (activeDepths m d)
    (List.finRange m).flatMap (wordsAt hd u W raw table origin rank) =
      (SelectorInit.indices bs).flatMap (fun ix => (SelectorInit.fields u raw table origin rank ix).map Prod.snd) := by
  intro bs
  unfold SelectorInit.indices
  simp only [List.flatMap_assoc, List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  exact wordsAt_eq hd hW rank j

end Rubik.Cube.Slotnet61.SelectorDepth
