module

public import Rubik.Slotnet61SelectorCandidate
import Mathlib.Tactic

/-! The emitted order is depth, candidate, incidence, then column rank. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.SelectorCandidate

open GeometryEnumeration IntegerScores IntegerScores.DepthPass
open SelectorHeaderWriter (Parameters)

attribute [local irreducible] letters

def parameters (m raw table origin dep cand terms : ℕ) : Parameters :=
  ⟨m, raw, table, origin, dep, cand, terms, 0, 0, 0, 0, 0, 0⟩

theorem columnRanks_length (rank : EvenWires ≃ Fin letters) :
    (columnRanks rank).length = letters := by
  simp only [columnRanks, List.length_map, Finset.length_toList, Finset.card_univ]
  exact letters_eq.symm

private theorem zip_flat {α β γ : Type} (f : α → List β) (g : β × ℕ → List γ)
    {s : ℕ} (hs : ∀ a, (f a).length = s) (xs : List α) (start : ℕ) :
    ((xs.flatMap f).zipIdx (start * s)).flatMap g =
      (xs.zipIdx start).flatMap (fun x => ((f x.1).zipIdx (x.2 * s)).flatMap g) := by
  induction xs generalizing start with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.zipIdx_append, List.flatMap_append, List.zipIdx_cons, List.flatMap_cons, hs]
    rw [show start * s + s = (start + 1) * s by ring, ih]

private theorem zip_shift {α : Type} (xs : List α) (start : ℕ) :
    xs.zipIdx start = xs.zipIdx.map (fun x => (x.1, start + x.2)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_zipIdx, List.getElem_map, Nat.zero_add]

/-- A replay of the incidence array has exactly the order of selector
descriptors required by the core, with the right offset across blocks. -/
theorem records_eq_trials {m d raw table origin u W : ℕ} (hd : d ≤ m) (rank : EvenWires ≃ Fin letters)
    (j : Fin m) (i : Fin letters) :
    let ranks := columnRanks rank
    let xs := incidences hd u W j
    let rs := trials hd u W j ranks
    let p := parameters m raw table origin j.val i.val rs.length
    records p u ranks xs = (trialDescriptors raw table origin j i rs
      (fun s h => weight (11440 * u) h (substripLimit s u))).flatten := by
  intro ranks xs rs p
  change records p u ranks xs =
    (rs.zipIdx.flatMap fun (t, k) =>
      selectorWords m raw table origin j.val i.val rs.length k t.1.1.stage.val t.1.1.interval.first
        t.1.2.val t.2.val (weight (11440 * u) t.1.1.interval.height (substripLimit t.1.1.stage u)))
  let g (q : Trial m × ℕ) :=
    selectorWords m raw table origin j.val i.val rs.length q.2 q.1.1.1.stage.val q.1.1.1.interval.first
      q.1.1.2.val q.1.2.val (weight (11440 * u) q.1.1.1.interval.height (substripLimit q.1.1.1.stage u))
  have he : rs = xs.flatMap (fun q => ranks.map (q, ·)) := trials_eq_incidences hd u W j ranks
  change _ = rs.zipIdx.flatMap g
  have hr : ranks.length = letters := columnRanks_length rank
  rw [he, ← Nat.zero_mul letters, zip_flat _ g (fun _ => (List.length_map ..).trans hr)]
  unfold records
  apply List.flatMap_congr
  intro v _
  rw [List.zipIdx_map, List.flatMap_map, zip_shift ranks (v.2 * letters)]
  simp only [SelectorRanks.records, List.flatMap_map, SelectorRanks.word,
    SelectorRanks.update, atIncidence, SelectorIncidence.Parameters.withIncidence, Parameters.words, parameters,
    p, g, Prod.map, id, Nat.zero_add]

end Rubik.Cube.Slotnet61.SelectorCandidate
