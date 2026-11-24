module

public import Rubik.OddHTMCanonicalSelection
public meta import Rubik.OddHTMCoverTable
import Mathlib.Tactic

/-! Verify the alias and trit lookups of the published edge-cover table. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def coverKeySequence : List CoverKey :=
  flipMasks.flatMap fun f => middleMasks.map fun m => (m, f)

theorem mem_coverKeySequence (k : CoverKey) :
    k ∈ coverKeySequence ↔ k.1 ∈ middleMasks ∧ k.2 ∈ flipMasks := by
  rcases k with ⟨m, f⟩
  simp [coverKeySequence, and_comm]

set_option maxRecDepth 4096 in
private theorem coverMaskLists_nodup : middleMasks.Nodup ∧ flipMasks.Nodup := by
  decide +native

theorem coverKeySequence_nodup : coverKeySequence.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => coverMaskLists_nodup.1.map (fun _ _ h => congrArg Prod.fst h), ?_⟩
  exact coverMaskLists_nodup.2.imp fun {a b} hab key ha hb => by
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨n, _, he⟩ := List.mem_map.mp hb
    exact hab (congrArg Prod.snd he).symm

def canonicalCoverEntries : List (CoverKey × ℕ) :=
  (coverKeySequence.filter fun k => canonicalCode preparedAxialViews k = k.code).zipIdx

theorem canonicalCoverEntries_keys :
    canonicalCoverEntries.map Prod.fst =
      coverKeySequence.filter (fun k => canonicalCode preparedAxialViews k = k.code) := by
  rw [canonicalCoverEntries, List.zipIdx_map_fst]

theorem canonicalCoverEntries_keys_nodup : (canonicalCoverEntries.map Prod.fst).Nodup := by
  rw [canonicalCoverEntries_keys]
  exact coverKeySequence_nodup.filter _

set_option maxRecDepth 8192 in
private theorem publishedCover_aliases_checked :
    (let table := publishedCover
     let views := preparedAxialViews
     coverKeySequence.all fun k =>
       table.selected k == (table.flags[canonicalCode views k]?.getD 0 != 0)) = true := by
  decide +native

theorem publishedCover_selected_eq_of_code {k q : CoverKey}
    (hk : k ∈ coverKeySequence) (hq : q ∈ coverKeySequence)
    (he : canonicalCode preparedAxialViews k = canonicalCode preparedAxialViews q) :
    publishedCover.selected k = publishedCover.selected q := by
  have hk' := beq_iff_eq.mp (List.all_eq_true.mp publishedCover_aliases_checked k hk)
  have hq' := beq_iff_eq.mp (List.all_eq_true.mp publishedCover_aliases_checked q hq)
  rw [hk', hq', he]

theorem publishedCover_selected_axial (w : List Turn) {a : PositionPerm}
    (ha : a ∈ axialSymmetries) :
    publishedCover.selected (axialJobKey a (jobKey w).1 (jobKey w).2).1 =
      publishedCover.selected (jobKey w).1 := by
  obtain ⟨v, _, hk⟩ := exists_axialWord ha w
  refine publishedCover_selected_eq_of_code ((mem_coverKeySequence _).mpr ?_) ?_
    (canonicalCode_axial w ha)
  · rw [← hk]
    exact validPackedKey_word v
  · exact (mem_coverKeySequence _).mpr (validPackedKey_word w)

set_option maxRecDepth 8192 in
private theorem publishedCover_trits_checked :
    (let table := publishedCover
     let data := publishedTrits
     canonicalCoverEntries.all fun (k, i) =>
       table.selected k == (data[i]?.getD 48 != 48)) = true := by
  decide +native

theorem publishedCover_selected_eq_trit {k : CoverKey} {i : ℕ}
    (h : (k, i) ∈ canonicalCoverEntries) :
    publishedCover.selected k = (publishedTrits[i]?.getD 48 != 48) :=
  beq_iff_eq.mp (List.all_eq_true.mp publishedCover_trits_checked (k, i) h)

end Rubik.Cube.Odd.HTM
