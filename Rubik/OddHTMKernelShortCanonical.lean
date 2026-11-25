module

public import Rubik.OddHTMKernelCanonicalBatch
public import Rubik.OddHTMKernelCanonicalCheck
public import Rubik.OddHTMKernelPhaseJobRecords
public import Rubik.OddHTMKernelShortHintsChecked
import Mathlib.Tactic

/-! Identify which short coset certificates occur in the selected canonical census. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option Elab.async false

attribute [local irreducible] canonicalJobs

noncomputable def shortCanonicalBase (slot : Nat) : Option (List (Fin 18)) :=
  (shortCosetJobs[slot]?.map ShortCosetCertificate.base).filter fun w => checkCanonical (recordedWordKey w)

noncomputable def shortCanonicalBases : List (List (Fin 18)) :=
  (List.range 672).filterMap shortCanonicalBase

noncomputable def shortCanonicalKeys : Finset ValidJobKey :=
  batchKeys (shortCanonicalBases.map fun w => w.map turnAt)

private theorem shortCanonicalBase_eq_some {slot : Nat} {w : List (Fin 18)} :
    shortCanonicalBase slot = some w ↔
      ∃ job, shortCosetJobs[slot]? = some job ∧ job.base = w ∧ IsCanonical (jobKey (w.map turnAt)) := by
  unfold shortCanonicalBase
  cases h : shortCosetJobs[slot]? with
  | none => simp
  | some job =>
    rw [Option.map_some, Option.filter_some]
    have test : checkCanonical (recordedWordKey job.base) = true ↔ IsCanonical (jobKey (job.base.map turnAt)) := by
      rw [recordedWordKey_eq, checkCanonical_word]
    by_cases ok : checkCanonical (recordedWordKey job.base) = true
    · rw [ite_eq_left ok]
      constructor
      · intro h
        have eq := Option.some.inj h
        subst w
        exact ⟨job, rfl, rfl, test.mp ok⟩
      · rintro ⟨other, eq, base, _⟩
        cases Option.some.inj eq
        exact congrArg some base
    · rw [ite_eq_right ok]
      constructor
      · intro h
        cases h
      · rintro ⟨other, eq, base, can⟩
        cases Option.some.inj eq
        subst w
        exact (ok (test.mpr can)).elim

private theorem shortCanonicalBase_mem {w : List (Fin 18)} (mem : w ∈ shortCanonicalBases) :
    ∃ job ∈ shortCosetJobs, job.base = w ∧ IsCanonical (jobKey (w.map turnAt)) := by
  unfold shortCanonicalBases at mem
  obtain ⟨slot, _, hs⟩ := List.mem_filterMap.mp mem
  obtain ⟨job, hd, hb, hc⟩ := shortCanonicalBase_eq_some.mp hs
  have hi : slot < shortCosetJobs.size := by
    by_contra! outside
    simp [Array.getElem?_eq_none outside] at hd
  rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hd
  exact ⟨job, hd ▸ Array.getElem_mem (i := slot) hi, hb, hc⟩

theorem shortCanonicalKeys_subset : shortCanonicalKeys ⊆ canonicalJobs := by
  apply batchKeys_subset
  intro w hw
  obtain ⟨base, hb, rfl⟩ := List.mem_map.mp hw
  obtain ⟨_, _, _, hc⟩ := shortCanonicalBase_mem hb
  exact hc

private theorem baseLength_bound {job : ShortCosetCertificate 16} (mem : job ∈ shortCosetJobs) :
    job.base.length ≤ 3 := by
  have checked := (Bool.and_eq_true_iff.mp (shortCosetJobs_checked job mem)).2
  rw [ShortCosetCertificate.base, decodeWord_length]
  cases h : job.alternate with
  | none =>
    rw [h, decide_eq_true_eq] at checked
    omega
  | some data =>
    obtain ⟨len, code, i⟩ := data
    rw [h, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact checked.1

private theorem findRosterBase (entry : List Turn) (hl : entry.length ≤ 3) :
    ∃ (slot : Nat) (job : ShortCosetCertificate 16), shortCosetJobs[slot]? = some job ∧ phaseOne (eval action (job.base.map turnAt)) =
      phaseOne (eval action (undo inverseTurn entry)) := by
  have turnCodes (w : List Turn) : ∃ codes : List (Fin 18), codes.map turnAt = w := by
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons t ts ih =>
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem (mem_turns t)
      obtain ⟨codes, rfl⟩ := ih
      exact ⟨⟨i, turnCount ▸ hi⟩ :: codes, congrArg (· :: codes.map turnAt) he⟩
  obtain ⟨codes, hs⟩ := turnCodes (undo inverseTurn entry)
  have len : codes.length ≤ 3 := by rwa [← undo_length inverseTurn entry, ← hs, List.length_map] at hl
  obtain ⟨i, hi⟩ := shortCosetHints_complete ⟨codes.length, by omega⟩ ⟨shortWordAddress codes, shortWordAddress_lt codes⟩
  change checkShortRosterWord shortCosetJobs (shortWordAt codes.length (shortWordAddress codes)) i = true at hi
  rw [shortWordAt_address] at hi
  cases hd : shortCosetJobs[i]? with
  | none => simp [checkShortRosterWord, hd] at hi
  | some job =>
    have hlt : i < shortCosetJobs.size := by
      by_contra! outside
      simp [Array.getElem?_eq_none outside] at hd
    have mem : job ∈ shortCosetJobs := by
      rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hd
      exact hd ▸ Array.getElem_mem (i := i) hlt
    have sig : wordPhaseSignature codes = job.signature := by
      simpa only [checkShortRosterWord, hd, Option.any_some, beq_iff_eq] using hi
    refine ⟨i, job, hd, ?_⟩
    rw [← hs]
    exact phaseOne_eq_of_wordPhaseSignature_eq
      ((ShortCosetCertificate.signature_correct (shortCosetJobs_checked job mem)).trans sig.symm)

/-- A word's key occurs in the short batch exactly when it is canonical and has
a phase-two entry of at most three turns. -/
theorem mem_shortCanonicalKeys (w : List Turn) :
    validWordKey w ∈ shortCanonicalKeys ↔ IsCanonical (jobKey w) ∧
      ∃ entry : List Turn, entry.length ≤ 3 ∧ eval action entry * eval action w ∈ phaseStabilizer := by
  constructor
  · intro mem
    have canonical := (mem_canonicalJobs _).mp (shortCanonicalKeys_subset mem)
    rw [validWordKey_unpack] at canonical
    obtain ⟨v, hv, eq⟩ := mem_batchKeys.mp mem
    obtain ⟨codes, hc, rfl⟩ := List.mem_map.mp hv
    obtain ⟨job, hj, rfl, _⟩ := shortCanonicalBase_mem hc
    have phase : phaseOne (eval action (job.base.map turnAt)) = phaseOne (eval action w) :=
      phaseOne_of_jobKey_eq (by simpa only [validWordKey_unpack] using congrArg ValidJobKey.unpack eq)
    refine ⟨canonical, undo inverseTurn (job.base.map turnAt), ?_, ?_⟩
    · simpa only [undo_length, List.length_map] using baseLength_bound hj
    · rw [eval_undo action inverseTurn inverseTurn_action]
      exact phaseOne_eq_iff.mp phase.symm
  · rintro ⟨canonical, entry, length, enters⟩
    obtain ⟨slot, job, hj, hp⟩ := findRosterBase entry length
    have inversePhase : phaseOne (eval action (undo inverseTurn entry)) = phaseOne (eval action w) := by
      apply Eq.symm
      apply phaseOne_eq_iff.mpr
      rw [eval_undo action inverseTurn inverseTurn_action, inv_inv]
      exact enters
    have same := hp.trans inversePhase
    have sameKey : jobKey (job.base.map turnAt) = jobKey w := by
      simpa only [decodeJobKey_word] using congrArg decodeJobKey same
    have range : slot ∈ List.range 672 := by
      apply List.mem_range.mpr
      have bound : slot < shortCosetJobs.size := by
        by_contra! outside
        simp [Array.getElem?_eq_none outside] at hj
      rw [shortCosetJobs_size] at bound
      omega
    have found : shortCanonicalBase slot = some job.base :=
      shortCanonicalBase_eq_some.mpr ⟨job, hj, rfl, sameKey.symm ▸ canonical⟩
    have listed : job.base ∈ shortCanonicalBases := List.mem_filterMap.mpr ⟨slot, range, found⟩
    apply mem_batchKeys.mpr
    refine ⟨job.base.map turnAt, List.mem_map.mpr ⟨_, listed, rfl⟩, ?_⟩
    unfold validWordKey
    exact congrArg decodeReachableKey (Subtype.ext same)

theorem shortCanonicalKeys_solved (ball : Phase17BallSound)
    (w : List Turn) (mem : validWordKey w ∈ shortCanonicalKeys) : SolvedBy 20 (eval action w) := by
  obtain ⟨_, entry, length, enters⟩ := (mem_shortCanonicalKeys w).mp mem
  exact solvedBy_twenty_of_three_turn_entry ball w entry length enters

private def shortRecordedAddress (w : List (Fin 18)) : Nat :=
  recordedJobAddress (recordedWordKey w)

private noncomputable def shortCanonicalBlock (b : Nat) : List Nat :=
  ((List.range' (32 * b) 32).filterMap shortCanonicalBase).map shortRecordedAddress

private theorem shortCanonicalBlock0_checked : shortCanonicalBlock 0 = [0] := by
  decide +kernel

private theorem shortCanonicalBlock1_checked : shortCanonicalBlock 1 = [399929749, 1409895383] := by
  decide +kernel

private theorem shortCanonicalBlock2_checked : shortCanonicalBlock 2 = [336835591, 475124299] := by
  decide +kernel

private theorem shortCanonicalBlock3_checked : shortCanonicalBlock 3 = [14067438, 5319000] := by
  decide +kernel

private theorem shortCanonicalBlock4_checked : shortCanonicalBlock 4 = [] := by
  decide +kernel

private theorem shortCanonicalBlock5_checked : shortCanonicalBlock 5 = [] := by
  decide +kernel

private theorem shortCanonicalBlock6_checked : shortCanonicalBlock 6 = [] := by
  decide +kernel

private theorem shortCanonicalBlock7_checked : shortCanonicalBlock 7 = [] := by
  decide +kernel

private theorem shortCanonicalBlock8_checked : shortCanonicalBlock 8 = [] := by
  decide +kernel

private theorem shortCanonicalBlock9_checked : shortCanonicalBlock 9 = [] := by
  decide +kernel

private theorem shortCanonicalBlock10_checked : shortCanonicalBlock 10 = [909177328, 13443736, 14559834] := by
  decide +kernel

private theorem shortCanonicalBlock11_checked : shortCanonicalBlock 11 = [] := by
  decide +kernel

private theorem shortCanonicalBlock12_checked : shortCanonicalBlock 12 = [] := by
  decide +kernel

private theorem shortCanonicalBlock13_checked : shortCanonicalBlock 13 = [520866241] := by
  decide +kernel

private theorem shortCanonicalBlock14_checked : shortCanonicalBlock 14 = [520861940] := by
  decide +kernel

private theorem shortCanonicalBlock15_checked : shortCanonicalBlock 15 = [4479408] := by
  decide +kernel

private theorem shortCanonicalBlock16_checked : shortCanonicalBlock 16 = [525520177, 390971575] := by
  decide +kernel

private theorem shortCanonicalBlock17_checked : shortCanonicalBlock 17 = [395589319, 534175819, 399964819] := by
  decide +kernel

private theorem shortCanonicalBlock18_checked : shortCanonicalBlock 18 = [] := by
  decide +kernel

private theorem shortCanonicalBlock19_checked : shortCanonicalBlock 19 = [529819892] := by
  decide +kernel

private theorem shortCanonicalBlock20_checked : shortCanonicalBlock 20 = [] := by
  decide +kernel

/-- Checked ranks of the canonical keys represented by the short coset roster. -/
def shortCanonicalRanks : List Nat := [
  0, 399929749, 1409895383, 336835591, 475124299, 14067438,
  5319000, 909177328, 13443736, 14559834, 520866241, 520861940,
  4479408, 525520177, 390971575, 395589319, 534175819, 399964819,
  529819892
]

private theorem shortCanonicalRanks_checked :
    shortCanonicalBases.map shortRecordedAddress = shortCanonicalRanks := by
  have ranges : List.range 672 =
      List.range' 0 32 ++
      List.range' 32 32 ++
      List.range' 64 32 ++
      List.range' 96 32 ++
      List.range' 128 32 ++
      List.range' 160 32 ++
      List.range' 192 32 ++
      List.range' 224 32 ++
      List.range' 256 32 ++
      List.range' 288 32 ++
      List.range' 320 32 ++
      List.range' 352 32 ++
      List.range' 384 32 ++
      List.range' 416 32 ++
      List.range' 448 32 ++
      List.range' 480 32 ++
      List.range' 512 32 ++
      List.range' 544 32 ++
      List.range' 576 32 ++
      List.range' 608 32 ++
      List.range' 640 32 := by decide +kernel
  rw [shortCanonicalBases, ranges]
  simp only [List.filterMap_append, List.map_append]
  have block0 := shortCanonicalBlock0_checked
  have block1 := shortCanonicalBlock1_checked
  have block2 := shortCanonicalBlock2_checked
  have block3 := shortCanonicalBlock3_checked
  have block4 := shortCanonicalBlock4_checked
  have block5 := shortCanonicalBlock5_checked
  have block6 := shortCanonicalBlock6_checked
  have block7 := shortCanonicalBlock7_checked
  have block8 := shortCanonicalBlock8_checked
  have block9 := shortCanonicalBlock9_checked
  have block10 := shortCanonicalBlock10_checked
  have block11 := shortCanonicalBlock11_checked
  have block12 := shortCanonicalBlock12_checked
  have block13 := shortCanonicalBlock13_checked
  have block14 := shortCanonicalBlock14_checked
  have block15 := shortCanonicalBlock15_checked
  have block16 := shortCanonicalBlock16_checked
  have block17 := shortCanonicalBlock17_checked
  have block18 := shortCanonicalBlock18_checked
  have block19 := shortCanonicalBlock19_checked
  have block20 := shortCanonicalBlock20_checked
  unfold shortCanonicalBlock at block0 block1 block2 block3 block4 block5 block6 block7 block8 block9 block10 block11 block12 block13 block14 block15 block16 block17 block18 block19 block20
  simp only [Nat.reduceMul] at block0 block1 block2 block3 block4 block5 block6 block7 block8 block9 block10 block11 block12 block13 block14 block15 block16 block17 block18 block19 block20
  simp only [block0, block1, block2, block3, block4, block5, block6,
    block7, block8, block9, block10, block11, block12, block13,
    block14, block15, block16, block17, block18, block19, block20]
  rfl

private theorem shortCanonicalRanks_eq :
    shortCanonicalBases.map shortRecordedAddress =
      shortCanonicalBases.map fun w => packedJobAddress (jobKey (w.map turnAt)) := by
  apply List.map_congr_left
  intro b _
  rw [shortRecordedAddress, recordedWordKey_eq, ← validWordKey_unpack]
  exact recordedJobAddress_eq (validWordKey (b.map turnAt))

theorem rank_mem_of_mem_shortCanonicalKeys {key : ValidJobKey} (mem : key ∈ shortCanonicalKeys) :
    key.rank.val ∈ shortCanonicalRanks := by
  rw [shortCanonicalKeys, mem_batchKeys] at mem
  obtain ⟨w, hw, eq⟩ := mem
  obtain ⟨base, hb, rfl⟩ := List.mem_map.mp hw
  rw [← eq, ValidJobKey.rank_val, validWordKey_unpack, ← shortCanonicalRanks_checked, shortCanonicalRanks_eq]
  exact List.mem_map.mpr ⟨base, hb, rfl⟩

/-- The selected canonical census contains nineteen cosets with entries of at most three turns. -/
theorem shortCanonicalKeys_card : shortCanonicalKeys.card = 19 := by
  rw [shortCanonicalKeys, batchKeys_card]
  · rw [List.length_map]
    have lengths := congrArg (@List.length Nat) shortCanonicalRanks_checked
    simp only [shortCanonicalRanks, List.length_map, List.length_cons, List.length_nil, Nat.reduceAdd] at lengths
    exact lengths
  · rw [List.map_map, Function.comp_def, ← shortCanonicalRanks_eq, shortCanonicalRanks_checked]
    decide +kernel

theorem deeperCanonicalKeys_card : (canonicalJobs \ shortCanonicalKeys).card = 55882277 := by
  rw [remainingCanonical_card shortCanonicalKeys_subset, shortCanonicalKeys_card]

/-- Complete the twenty-turn bound using a counted cover of the deeper canonical keys. -/
theorem diameter_twenty_of_counted_deeper_batch (ball : Phase17BallSound) {solved : Finset ValidJobKey}
    (subset : solved ⊆ canonicalJobs \ shortCanonicalKeys)
    (solve : ∀ w : List Turn, validWordKey w ∈ solved → SolvedBy 20 (eval action w))
    (complete : 55882277 ≤ solved.card) : OuterDiameterLE 20 := by
  have separate : Disjoint shortCanonicalKeys solved := by
    rw [Finset.disjoint_left]
    exact fun _ short deep => (Finset.mem_sdiff.mp (subset deep)).2 short
  have chosen : solved ⊆ canonicalJobs := fun _ mem => (Finset.mem_sdiff.mp (subset mem)).1
  apply diameter_of_disjoint_canonical_batches shortCanonicalKeys_subset chosen separate
    (shortCanonicalKeys_solved ball) solve
  rw [shortCanonicalKeys_card]
  omega

end Rubik.Cube.Odd.HTM.KernelCover
