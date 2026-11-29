module

public import Rubik.OddHTMDiameterEndgame
public import Rubik.OddHTMDiameterFinishData
import Mathlib.Tactic

/-! Soundness of the cached entries and of the endgame coverage rows. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterEndgame

open DiameterJoint (pairImage)
open DiameterOrbit (field)

private theorem batchEntry_mem {n : Nat} (batches : Vector (List DiameterTail.Entry) n)
    (width : ∀ i : Fin n, batches[i.val].length = 32) (k : Fin (32 * n)) :
    batchEntry batches width k ∈ batches.toList.flatten := by
  let i : Fin n := ⟨k.val / 32, by have := k.isLt; omega⟩
  have hi : i.val < batches.toList.length := by simpa only [Vector.length_toList] using i.isLt
  exact List.mem_flatten.mpr ⟨batches[i.val], List.getElem_mem hi, List.getElem_mem _⟩

private theorem exists_batchEntry {n : Nat} (batches : Vector (List DiameterTail.Entry) n)
    (width : ∀ i : Fin n, batches[i.val].length = 32) {e : DiameterTail.Entry}
    (h : e ∈ batches.toList.flatten) : ∃ k : Fin (32 * n), batchEntry batches width k = e := by
  obtain ⟨batch, hm, he⟩ := List.mem_flatten.mp h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  have hj' : j < n := by simpa only [Vector.length_toList] using hj
  change e ∈ batches[j] at he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hi' : i < 32 := by simpa only [width ⟨j, hj'⟩] using hi
  refine ⟨⟨32 * j + i, by omega⟩, ?_⟩
  simp only [batchEntry, show (32 * j + i) / 32 = j by omega,
    show (32 * j + i) % 32 = i by omega]

theorem frontEntry_mem (i : FrontIndex) : frontEntry i ∈ DiameterTriple.levels12.toList.flatten :=
  batchEntry_mem DiameterTriple.levels12 frontWidth i

theorem tailEntry_mem (j : TailIndex) : tailEntry j ∈ DiameterTail.batches.toList.flatten :=
  batchEntry_mem DiameterTail.batches tailWidth j

theorem exists_frontEntry {e : DiameterTail.Entry} (h : e ∈ DiameterTriple.levels12.toList.flatten) :
    ∃ i : FrontIndex, frontEntry i = e := exists_batchEntry _ _ h

theorem exists_tailEntry {e : DiameterTail.Entry} (h : e ∈ DiameterTail.batches.toList.flatten) :
    ∃ j : TailIndex, tailEntry j = e := exists_batchEntry _ _ h

theorem length_of_check {code : Nat} {e : DiameterTail.Entry} (h : checkEntry code e = true) :
    lengthOf code = e.turnCount :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

private theorem image_of_check {code : Nat} {e : DiameterTail.Entry} (h : checkEntry code e = true)
    (i : Fin 16) : edge (image code i) = pairImage e (edge i) :=
  beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_finRange i))

theorem combined_of_checks {i : FrontIndex} {j : TailIndex}
    (ha : checkFront i = true) (hb : checkTail j = true) (k : Fin 16) :
    edge (combined (frontRecord i) (tailRecord j) k) =
      pairImage (frontEntry i) (pairImage (tailEntry j) (edge k)) := by
  rw [combined, image_of_check ha, image_of_check hb]

private theorem image_value (code : Nat) (i : Fin 16) :
    (image code i).val = packedImage (code / 32) i.val := by
  change (((code / 32) >>> (4 * i.val)) % 16) % 16 = _
  simp only [packedImage, Nat.mod_mod]

private theorem forward_value (s i : Fin 16) :
    (forward s i).val = packedImage forwardCodes[s.val] i.val := by
  change ((forwardCodes[s.val] >>> (4 * i.val)) % 16) % 16 = _
  simp only [packedImage, Nat.mod_mod]

private theorem backward_value (s i : Fin 16) :
    (backward s i).val = packedImage inverseCodes[s.val] i.val := by
  change ((inverseCodes[s.val] >>> (4 * i.val)) % 16) % 16 = _
  simp only [packedImage, Nat.mod_mod]

private theorem active_mem (k : Fin 7) : (active k).val ∈ activeStickers := by
  fin_cases k <;> decide +kernel

/-- An ordinary route agrees with the reoriented source on the active pivots. -/
theorem match_of_check {i : FrontIndex} {j : TailIndex} {r : Route}
    (h : checkMatch i j r false = true) : ∀ k : Fin 7,
      combined (frontRecord r.front) (tailRecord r.tail) (active k) =
        forward r.symmetry (combined (frontRecord i) (tailRecord j) (backward r.symmetry (active k))) := by
  simp only [checkMatch, checkMatchRecords, Bool.false_eq_true, ite_false, List.all_eq_true,
    beq_iff_eq] at h
  intro k
  apply Fin.ext
  simpa only [combined, image_value, forward_value, backward_value] using
    h (active k).val (active_mem k)

/-- For an inverted route, the product with the reoriented source fixes the active pivots. -/
theorem inverted_match_of_check {i : FrontIndex} {j : TailIndex} {r : Route}
    (h : checkMatch i j r true = true) : ∀ k : Fin 7,
      forward r.symmetry
        (combined (frontRecord i) (tailRecord j)
          (backward r.symmetry (combined (frontRecord r.front) (tailRecord r.tail) (active k)))) =
        active k := by
  simp only [checkMatch, checkMatchRecords, ite_true, List.all_eq_true, beq_iff_eq] at h
  intro k
  apply Fin.ext
  simpa only [combined, image_value, forward_value, backward_value] using
    h (active k).val (active_mem k)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem expensiveTails_eq (n : Fin 13) :
    expensiveTails n.val = (List.finRange 960).filter
      (fun j => decide (20 < n.val + lengthOf (tailRecord j))) := by
  fin_cases n <;> decide +kernel

private theorem code_in_cases (a : Nat) (js : List TailIndex) (row : Nat) {j : TailIndex}
    (h : checkCases a js row = true) (hj : j ∈ js) :
    ∃ code, checkCaseRecord a j code = true := by
  induction js generalizing row with
  | nil => simp at hj
  | cons k js ih =>
    simp only [checkCases, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨_, h.1⟩
    · exact ih (row >>> 27) h.2 hj

private theorem code_checked {i : FrontIndex} {j : TailIndex} {row : Nat}
    (h : checkRow i row = true) (hj : j ∈ expensiveTails (lengthOf (frontRecord i))) :
    ∃ code, checkCase i j code = true :=
  code_in_cases (frontRecord i) _ row h hj

theorem endpoint_of_row {i : FrontIndex} {j : TailIndex} {row : Nat}
    (h : checkRow i row = true) (hlen : lengthOf (frontRecord i) ≤ 12) :
    fits i j = true ∨ ∃ (r : Route) (reversed : Bool), checkMatch i j r reversed = true ∧
      (fits r.front r.tail = true ∨ ∃ d : DirectIndex, r.front = directFront d ∧
        r.tail = directTail d) := by
  by_cases hshort : lengthOf (frontRecord i) + lengthOf (tailRecord j) ≤ 20
  · exact Or.inl (by simp only [fits, fitsRecords, decide_eq_true hshort, Bool.true_or])
  have hj : j ∈ expensiveTails (lengthOf (frontRecord i)) := by
    rw [expensiveTails_eq ⟨lengthOf (frontRecord i), by omega⟩]
    exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (Nat.lt_of_not_le hshort)⟩
  obtain ⟨code, hc⟩ := code_checked h hj
  simp only [checkCase, checkCaseRecord] at hc
  split at hc
  · exact Or.inl hc
  · split at hc
    · simp only [checkRouteRecords, Bool.and_eq_true] at hc
      exact Or.inr ⟨_, _, hc.2, Or.inl hc.1⟩
    · exact Or.inr ⟨directRoute code, directReversed code, hc,
        Or.inr ⟨directIndex code, rfl, rfl⟩⟩

theorem choice_of_row {i : FrontIndex} {j : TailIndex} {row : Nat}
    (h : checkRow i row = true) (hlen : lengthOf (frontRecord i) ≤ 12)
    (stored : ∀ d : DirectIndex, checkStored d = true) :
    fits i j = true ∨ ∃ (r : Route) (reversed : Bool), checkMatch i j r reversed = true ∧
      (fits r.front r.tail = true ∨ ∃ reply, checkDirect r.front r.tail reply = true) := by
  rcases endpoint_of_row (j := j) h hlen with hfit | ⟨r, reversed, hmatch, hfit | ⟨d, ha, hb⟩⟩
  · exact Or.inl hfit
  · exact Or.inr ⟨r, reversed, hmatch, Or.inl hfit⟩
  · exact Or.inr ⟨r, reversed, hmatch, Or.inr ⟨directReply d, ha.symm ▸ hb.symm ▸ stored d⟩⟩

theorem difficultIndex_entry : tailEntry difficultIndex = DiameterFinish.difficultTail := by
  rfl

end Rubik.Cube.Odd.HTM.DiameterEndgame
