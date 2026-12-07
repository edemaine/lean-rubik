module

public import Rubik.Slotnet61LookaheadSelectorSetup
public import Rubik.Slotnet61LookaheadSelectorInit
import all Rubik.Slotnet61SelectorOrder
import all Rubik.Slotnet61SelectorStream
import Mathlib.Tactic

/-! Relate the arithmetic traversal to the exact order of selector terms. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.SelectorWorker

open GeometryEnumeration IntegerScores IntegerScores.DepthPass
open IntegerScores.DepthPass.SelectorInit (Index indices)
open SelectorLayout

attribute [local irreducible] letters

private def trialsAt {m : ℕ} (xs : List (Incidence m)) (ranks : List (Fin letters)) :=
  xs.flatMap fun q => ranks.map (q, ·)

private def trialParams {m : ℕ} (p : SelectorHeaderWriter.Parameters) (u : ℕ)
    (t : Trial m) (k : ℕ) : SelectorHeaderWriter.Parameters :=
  SelectorRanks.update
    (SelectorIncidence.Parameters.withIncidenceFor p t.1 (weights u)) k t.2.val

private theorem records_eq_trials {m : ℕ} (p : SelectorHeaderWriter.Parameters) (u : ℕ)
    (h0 : p.offset = 0) (xs : List (Incidence m)) (rank : EvenWires ≃ Fin letters) :
    SelectorCandidate.recordsFor config p (weights u) (columnRanks rank) xs =
      (trialsAt xs (columnRanks rank)).zipIdx.flatMap fun (t, k) =>
        (trialParams p u t k).wordsFor config := by
  let ranks := columnRanks rank
  let g : Trial m × ℕ → List ℕ := fun (t, k) => (trialParams p u t k).wordsFor config
  change _ = ((xs.flatMap fun q => ranks.map (q, ·)).zipIdx 0).flatMap g
  have hzip := SelectorCandidate.zip_flat (fun q : Incidence m => ranks.map (q, ·)) g
    (fun _ => (List.length_map ..).trans (SelectorCandidate.columnRanks_length rank)) xs 0
  simp only [Nat.zero_mul] at hzip
  rw [hzip]
  unfold SelectorCandidate.recordsFor
  apply List.flatMap_congr
  intro v _
  rw [List.zipIdx_map, List.flatMap_map, SelectorCandidate.zip_shift ranks (v.2 * letters)]
  simp only [SelectorRanks.recordsFor, List.flatMap_map, SelectorRanks.wordFor,
    SelectorRanks.update, SelectorCandidate.atIncidenceFor, SelectorIncidence.Parameters.withIncidenceFor,
    trialParams, g, Prod.map, id, h0, Nat.zero_add]
  rfl

private theorem incidence_entries {m d u W : ℕ} (hd : d ≤ m) (hW : 0 < W) (j : Fin m) :
    (incidences hd u W j).map (fun v => v.1.toEntry v.2) =
      adjacent (Lookahead.blocks u W (activeDepths m d)) j := by
  change _ = adjacent (gridSelectionFor selectionStages (fun i => blockWidth i u) W (activeDepths m d)) j
  rw [← depthEntries_eqFor selectionStages hd _ hW]
  simp only [incidences, depthEntriesFor, List.map_flatMap, List.map_map, Function.comp_def]
  rfl

private theorem trialsAt_eq {m d u W : ℕ} (hd : d ≤ m) (hW : 0 < W) (j : Fin m)
    (rank : EvenWires ≃ Fin letters) :
    (trialsAt (incidences hd u W j) (columnRanks rank)).map
      (fun t => (t.1.1.toEntry t.1.2, rank.symm t.2)) =
      trialList (Lookahead.blocks u W (activeDepths m d)) j := by
  rw [trialList, ← incidence_entries hd hW j, List.flatMap_map]
  simp only [trialsAt, List.map_flatMap, columnRanks, List.map_map, Function.comp_def,
    Equiv.symm_apply_apply]

private theorem fields_eq {m u raw routes origin : ℕ} {bs : List (SelectionBlock m)}
    (rank : EvenWires ≃ Fin letters) (idx : Index bs)
    (t : Trial m) (hh : 0 < t.1.1.interval.height)
    (ht : (trialList bs idx.depth).get idx.term = (t.1.1.toEntry t.1.2, rank.symm t.2)) :
    let p := SelectorCandidate.parameters m raw routes origin idx.depth.val idx.candidate.val
      (termCount bs idx.depth)
    (trialParams p u t idx.term.val).wordsFor config =
      (Lookahead.SelectorInit.fields u raw routes origin rank idx).map Prod.snd := by
  have hfirst : (firstRow (t.1.1.toEntry t.1.2)).val = t.1.1.interval.first :=
    firstRow_interval t.1.1.interval.fit hh _ rfl
  have hcard : (t.1.1.toEntry t.1.2).rows.card = t.1.1.interval.height := by
    simp only [Block.toEntry, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have he : idx.entryRank rank = (t.1.1.toEntry t.1.2, t.2) := by
    simp [Index.entryRank, ht]
  have hcol : ((t.1.1.toEntry t.1.2).column = idx.depth) = (t.1.2.val = idx.depth.val) :=
    propext Fin.ext_iff
  have ho : (idx.depth < (t.1.1.toEntry t.1.2).column) = (idx.depth.val < t.1.2.val) := rfl
  simp only [trialParams, SelectorRanks.update, SelectorIncidence.Parameters.withIncidenceFor,
    SelectorCandidate.parameters, SelectorHeaderWriter.Parameters.wordsFor,
    SelectorHeaderWriter.Parameters.orbitEnd, SelectorHeaderWriter.Parameters.cache,
    SelectorHeaderWriter.Parameters.choice, SelectorHeaderWriter.Parameters.termBaseFor,
    SelectorHeaderWriter.Parameters.selectorBaseFor, SelectorHeaderWriter.Parameters.trial, config,
    Lookahead.SelectorInit.fields, he, hcard, Layout.choiceFor, Layout.termPtr, Layout.selectorPtr,
    DepthSelection.termBase, DepthSelection.selectorBase, SelectorLayout.layout, cacheIndex, hfirst, hcol,
    ne_eq, List.map_cons, List.map_nil, Equiv.apply_symm_apply, Nat.zero_add, weights, SelectorLayout.termStart,
    Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc, ho]
  rfl

theorem wordsAt_eq {m d u W raw routes origin : ℕ} (hd : d ≤ m) (hu : 0 < u) (hW : 0 < W)
    (rank : EvenWires ≃ Fin letters) (j : Fin m) :
    let bs := Lookahead.blocks u W (activeDepths m d)
    wordsAt hd u W raw routes origin rank j =
      (List.finRange letters).flatMap (fun i => (List.finRange (termCount bs j)).flatMap fun k =>
        (Lookahead.SelectorInit.fields u raw routes origin rank ⟨j, i, k⟩).map Prod.snd) := by
  intro bs
  unfold wordsAt SelectorDepth.recordsFor
  rw [SelectorDepth.range_finRange, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  let xs := incidences hd u W j
  let ts := trialsAt xs (columnRanks rank)
  let p := SelectorCandidate.parameters m raw routes origin j.val i.val (termCount bs j)
  have hp : xs.length * letters = termCount bs j := incidence_terms hd hu hW j
  simp only [SelectorDepth.parameters, SelectorCandidate.parameters] at *
  change SelectorCandidate.recordsFor config
    (SelectorCandidate.parameters m raw routes origin j.val i.val (xs.length * letters))
    (weights u) (columnRanks rank) xs = _
  rw [hp, records_eq_trials _ u rfl]
  have ht := trialsAt_eq hd hW j rank (u := u)
  change ts.map _ = trialList bs j at ht
  have hn : ts.length = (trialList bs j).length := by
    simpa only [List.length_map] using congrArg List.length ht
  change List.flatten (ts.zipIdx.map _) = List.flatten _
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp only [List.length_map, List.length_zipIdx, List.length_finRange, termCount, hn]
  · intro k ha hb
    have hk : k < ts.length := by simpa only [List.length_map, List.length_zipIdx] using ha
    let t := ts[k]
    have hm : t ∈ ts := List.getElem_mem hk
    obtain ⟨v, hv, hc⟩ := List.mem_flatMap.mp hm
    obtain ⟨c, _, hvc⟩ := List.mem_map.mp hc
    have hheight := block_height_posFor selectionStages (mem_incidences hv).1
    have hout : 0 < t.1.1.interval.height := by rw [← hvc]; exact hheight
    have he : (trialList bs j).get ⟨k, hn ▸ hk⟩ =
        (t.1.1.toEntry t.1.2, rank.symm t.2) := by
      have h := congrArg (fun l => l[k]?) ht
      rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
        List.getElem?_eq_getElem (hn ▸ hk)] at h
      exact (Option.some.inj h).symm
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_finRange, Nat.zero_add]
    exact fields_eq rank ⟨j, i, ⟨k, show k < (trialList bs j).length from hn ▸ hk⟩⟩ t hout he

theorem full_stream_eq {m d u W raw routes origin : ℕ} (hd : d ≤ m) (hu : 0 < u) (hW : 0 < W)
    (rank : EvenWires ≃ Fin letters) :
    let bs := Lookahead.blocks u W (activeDepths m d)
    SelectorSetup.words hd u W raw routes origin rank =
      (indices bs).flatMap (fun ix => (Lookahead.SelectorInit.fields u raw routes origin rank ix).map Prod.snd) := by
  intro bs
  unfold SelectorSetup.words indices
  simp only [List.flatMap_assoc, List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  exact wordsAt_eq hd hu hW rank j

end Rubik.Cube.Slotnet61.Lookahead.SelectorWorker
