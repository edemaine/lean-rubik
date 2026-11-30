module

public import Rubik.Slotnet61GridIncidenceScan
public import Rubik.Slotnet61SelectorRanks
public import Rubik.Slotnet61WeightTable
import Mathlib.Tactic

/-! The packed incidence stream is the outer list of the selector's
column-letter loop. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GeometryEnumeration

open IntegerScores

attribute [local irreducible] letters

abbrev Incidence (m : ℕ) := Block m × Fin m

def incidences {m d : ℕ} (hd : d ≤ m) (u W : ℕ) (j : Fin m) : List (Incidence m) :=
  (blocks hd u W).flatMap fun b => (b.columnsAt d W j).map (fun c => (b, c))

def Incidence.words {m : ℕ} (v : Incidence m) : List ℕ :=
  IncidenceWriter.row v.1 v.2.val

theorem incidences_words {m d : ℕ} (hd : d ≤ m) (u W : ℕ) (j : Fin m) :
    (incidences hd u W j).flatMap Incidence.words = GridIncidenceScan.records hd u W j := by
  rw [GridIncidenceScan.records_eq]
  simp only [incidences, List.flatMap_assoc, List.flatMap_map, Incidence.words]
  rfl

theorem incidences_length {m d : ℕ} (hd : d ≤ m) (u W : ℕ) (j : Fin m) :
    (incidences hd u W j).length = (depthEntries hd u W j).length := by
  simp only [incidences, depthEntries, Block.atDepth, List.length_flatMap, List.length_map]

theorem mem_incidences {m d u W : ℕ} {hd : d ≤ m} {j : Fin m} {v : Incidence m}
    (h : v ∈ incidences hd u W j) : v.1 ∈ blocks hd u W ∧ v.2 ∈ v.1.columnsAt d W j := by
  obtain ⟨b, hb, hy⟩ := List.mem_flatMap.mp h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
  exact ⟨hb, hc⟩

theorem incidence_height_le {m d u W : ℕ} {hd : d ≤ m} {j : Fin m} {v : Incidence m}
    (h : v ∈ incidences hd u W j) :
    v.1.interval.height ≤ tableHeight m u v.1.stage := by
  obtain ⟨k, _, hs⟩ := List.mem_flatMap.mp (mem_incidences h).1
  obtain ⟨i, _, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hs
  rw [← he]
  have hfit : b.height ≤ m := by have h := b.fit; omega
  refine le_min hfit ?_
  have hh := (List.mem_filter.mp hb).1
  obtain ⟨t, ht⟩ := List.mem_ofFn.mp hh
  rw [← ht]
  exact min_le_left (substripWidth i u) (stripHeight d W k - t.val * substripWidth i u)

theorem trials_eq_incidences {m d : ℕ} (hd : d ≤ m) (u W : ℕ) (j : Fin m) (ranks : List (Fin letters)) :
    trials hd u W j ranks = (incidences hd u W j).flatMap fun q => ranks.map (q, ·) := by
  simp only [trials, incidences, List.flatMap_assoc, List.flatMap_map]

end Rubik.Cube.Slotnet61.GeometryEnumeration
