module

public import Rubik.OddHTMDiameterPairData
public import Rubik.OddHTMPackedWordCertificate

/-! Check the recorded solutions for the first four edge pivots. Each batch
follows the order of the two existing pair tables. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.DiameterJoint

open WordCertificate

/-- A length and a word encoded in five-bit turn indices. -/
structure Reply where
  turnCount : Nat
  turnCodes : Nat

def Reply.word (reply : Reply) : List (Fin 18) :=
  decodeWord reply.turnCount reply.turnCodes

def Reply.image (reply : Reply) : Fin 54 → Fin 54 :=
  applyPackedWord reply.turnCount reply.turnCodes

def pairImage (entry : DiameterTail.Entry) : Fin 54 → Fin 54 :=
  applyPackedWord entry.turnCount entry.turnCodes

/-- Check that the reply fixes the corners and matches the four edge pivots
of the product of the two pair words. -/
def checkReply (a b : DiameterTail.Entry) (reply : Reply) : Bool :=
  decide (reply.turnCount ≤ 18) &&
    ([20, 23, 28, 31, 41, 44, 49, 52] : List (Fin 54)).all (fun i => reply.image i == i) &&
    ([3, 5] : List (Fin 54)).all (fun i => reply.image i == pairImage a i) &&
    ([8, 10] : List (Fin 54)).all (fun i => reply.image i == pairImage a (pairImage b i))

def expensiveSeconds (a : DiameterTail.Entry) : List DiameterTail.Entry :=
  DiameterPair.levels10.toList.flatten.filter (fun b => decide (18 < a.turnCount + b.turnCount))

def checkAligned {α β : Type} (check : α → β → Bool) (xs : List α) (ys : List β) : Bool :=
  xs.length == ys.length && (xs.zip ys).all (fun (x, y) => check x y)

private theorem checkAligned_exists {α β : Type} {check : α → β → Bool} {xs : List α}
    {ys : List β} {x : α} (h : checkAligned check xs ys = true) (hx : x ∈ xs) :
    ∃ y ∈ ys, check x y = true := by
  simp only [checkAligned, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hy : i < ys.length := h.1 ▸ hi
  have hz : i < (xs.zip ys).length := by
    rw [List.length_zip]
    exact Nat.lt_min.mpr ⟨hi, hy⟩
  have hmem : (xs[i], ys[i]) ∈ xs.zip ys := by
    rw [← List.getElem_zip (h := hz)]
    exact List.getElem_mem hz
  exact ⟨ys[i], List.getElem_mem hy, h.2 _ hmem⟩

def checkRow (a : DiameterTail.Entry) (replies : List Reply) : Bool :=
  if a.turnCount ≤ 7 then replies.isEmpty
  else checkAligned (checkReply a) (expensiveSeconds a) replies

/-- Replay the recorded replies for one batch of first-pair words. -/
def checkBatch (entries : List DiameterTail.Entry) (rows : List (List Reply)) : Bool :=
  checkAligned checkRow entries rows

theorem exists_reply_of_checkBatch {entries : List DiameterTail.Entry} {rows : List (List Reply)}
    {a b : DiameterTail.Entry} (h : checkBatch entries rows = true) (ha : a ∈ entries)
    (hb : b ∈ DiameterPair.levels10.toList.flatten) (hblen : b.turnCount ≤ 11)
    (hbudget : 18 < a.turnCount + b.turnCount) : ∃ reply, checkReply a b reply = true := by
  have halong : ¬ a.turnCount ≤ 7 := by omega
  change checkAligned checkRow entries rows = true at h
  obtain ⟨replies, _, hrow⟩ := checkAligned_exists h ha
  simp only [checkRow, ite_eq_right halong] at hrow
  have hbm : b ∈ expensiveSeconds a :=
    List.mem_filter.mpr ⟨hb, decide_eq_true_eq.mpr hbudget⟩
  obtain ⟨reply, _, hc⟩ := checkAligned_exists hrow hbm
  exact ⟨reply, hc⟩

end Rubik.Cube.Odd.HTM.DiameterJoint
