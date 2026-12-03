module

public import Rubik.Slotnet61LookaheadSparseCertificate
public import Rubik.NetworkWeightBitmap
import all Rubik.Slotnet61LookaheadEligibility
import Mathlib.Tactic

/-! A backward palette table can be stored by wire rather than by input rank.
Every row carries unit weight. A stage only reorders and concatenates the wire
columns, and equal rows account for distinct successful continuation words. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

/-- The candidate inputs of all bad continuations, retaining multiplicity. -/
def paletteOccurrences : List (SwapOptions 24) → List PaletteState
  | [] => (paletteRows paletteTerminalRows).map Prod.fst
  | stage :: rest =>
    let prior := paletteOccurrences rest
    prior.map (paletteStep stage false).symm ++ prior.map (paletteStep stage true).symm

theorem paletteOccurrences_length (stages : List (SwapOptions 24)) :
    (paletteOccurrences stages).length = 6 * 2 ^ stages.length := by
  induction stages with
  | nil => decide +kernel
  | cons stage rest ih =>
    simp only [paletteOccurrences, List.length_append, List.length_map, List.length_cons,
      ih, pow_succ, Nat.mul_two, Nat.mul_add]

theorem paletteOccurrences_count (stages : List (SwapOptions 24)) (x : PaletteState) :
    (paletteOccurrences stages).count x =
      continuationCount firstPaletteTerminal (stages.map paletteStep) x := by
  induction stages generalizing x with
  | nil =>
    have seeds : ((paletteRows paletteTerminalRows).map Prod.fst).map (fun v => (v, 1)) =
        paletteRows paletteTerminalRows := by decide +kernel
    change ((paletteRows paletteTerminalRows).map Prod.fst).count x = (firstPaletteTerminal x).toNat
    rw [← paletteTerminalRows_sound]
    conv_rhs => rw [← seeds]
    generalize (paletteRows paletteTerminalRows).map Prod.fst = rows
    induction rows with
    | nil => rfl
    | cons v rows ih =>
      simp only [List.count_cons, List.map_cons, sparseCount, List.sum_cons, beq_iff_eq] at ih ⊢
      rw [← ih, Nat.add_comm]
  | cons stage rest ih =>
    simp only [paletteOccurrences, List.count_append, List.map_cons, continuationCount]
    have pull (e : Equiv.Perm PaletteState) :
        ((paletteOccurrences rest).map e.symm).count x =
          (paletteOccurrences rest).count (e x) := by
      generalize paletteOccurrences rest = rows
      induction rows with
      | nil => rfl
      | cons y rows ih =>
        simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, Equiv.symm_apply_eq]
    rw [pull, pull, ih, ih]

/-- Read either the group flag or the first color flag on one wire. -/
def paletteWire (color : Bool) (wire : Fin 24) (x : PaletteState) : Bool :=
  (if color then x.2 else x.1).getLsbD wire.val

private theorem paletteWire_pull (stage : SwapOptions 24) (bit color : Bool)
    (wire : Fin 24) (x : PaletteState) :
    paletteWire color wire ((paletteStep stage bit).symm x) =
      paletteWire color (wirePermutation (stage bit) wire) x := by
  have forward (z : BitVec 24) :
      eval bitSwap (stage bit) z =
        pack (fun i => z.getLsbD ((wirePermutation (stage bit)).symm i).val) := by
    let input (i : Fin 24) := z.getLsbD i.val
    have hz : pack input = z := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      exact getLsbD_pack input ⟨i, hi⟩
    calc
      _ = eval bitSwap (stage bit) (pack (id ∘ input)) := congrArg _ hz.symm
      _ = _ := by rw [← packing_commutes, colorSwap_word]; rfl
  have backward (z : BitVec 24) :
      ((eval bitSwap (stage bit)).symm z).getLsbD wire.val =
        z.getLsbD (wirePermutation (stage bit) wire).val := by
    conv_rhs => rw [← (eval bitSwap (stage bit)).apply_symm_apply z, forward, getLsbD_pack,
        Equiv.symm_apply_apply]
  cases color
  · exact backward x.1
  · exact backward x.2

def seedColumn (color : Bool) (wire : Fin 24) : List PaletteState → Nat
  | [] => 0
  | x :: tail => appendBitmap 1 (paletteWire color wire x).toNat (seedColumn color wire tail)

private theorem seedColumn_testBit (color : Bool) (wire : Fin 24) (rows : List PaletteState)
    (lane : Nat) (h : lane < rows.length) :
    (seedColumn color wire rows).testBit lane = paletteWire color wire rows[lane] := by
  induction rows generalizing lane with
  | nil => simp at h
  | cons x tail ih =>
    cases lane with
    | zero =>
      rw [seedColumn, appendBitmap_testBit_low _ _ _ _ (by decide)]
      change (paletteWire color wire x).toNat.testBit 0 = paletteWire color wire x
      cases paletteWire color wire x <;> rfl
    | succ k =>
      rw [seedColumn, appendBitmap_testBit_high _ _ _ _ (by omega)]
      exact ih k (by simp only [List.length_cons] at h; omega)

/-- Store the reverse route multiset as 48 independent bit columns. A branch
only selects a column, so it has no row permutation to check. -/
def paletteColumn (color : Bool) : List (SwapOptions 24) → Fin 24 → Nat
  | [], wire => seedColumn color wire (paletteOccurrences [])
  | stage :: rest, wire =>
    let left := wirePermutation (stage false) wire
    let right := wirePermutation (stage true) wire
    let width := 6 * 2 ^ rest.length
    if left = right then
      PackedDigits.forceNat (paletteColumn color rest left) fun bits => appendBitmap width bits bits
    else appendBitmap width (paletteColumn color rest left) (paletteColumn color rest right)

theorem paletteColumn_cons (color : Bool) (stage : SwapOptions 24)
    (rest : List (SwapOptions 24)) (wire : Fin 24) :
    paletteColumn color (stage :: rest) wire = appendBitmap (6 * 2 ^ rest.length)
      (paletteColumn color rest (wirePermutation (stage false) wire))
      (paletteColumn color rest (wirePermutation (stage true) wire)) := by
  simp only [paletteColumn]
  split
  · rename_i same
    rw [PackedDigits.forceNat_eq, same]
  · rfl

theorem paletteColumn_testBit (color : Bool) (stages : List (SwapOptions 24))
    (wire : Fin 24) (lane : Nat) (h : lane < (paletteOccurrences stages).length) :
    (paletteColumn color stages wire).testBit lane =
      paletteWire color wire (paletteOccurrences stages)[lane] := by
  induction stages generalizing wire lane with
  | nil => exact seedColumn_testBit color wire _ lane h
  | cons stage rest ih =>
    rw [paletteColumn_cons, ← paletteOccurrences_length]
    let low := (paletteOccurrences rest).map (paletteStep stage false).symm
    let high := (paletteOccurrences rest).map (paletteStep stage true).symm
    change lane < (low ++ high).length at h
    change _ = paletteWire color wire (low ++ high)[lane]
    by_cases left : lane < (paletteOccurrences rest).length
    · have bound : lane < low.length := by simpa only [low, List.length_map] using left
      rw [appendBitmap_testBit_low _ _ _ _ left, ih _ _ left, List.getElem_append_left bound]
      simp only [low, List.getElem_map, paletteWire_pull]
    · have bound : low.length ≤ lane := by simp only [low, List.length_map]; omega
      have right : lane - (paletteOccurrences rest).length < (paletteOccurrences rest).length := by
        simp only [low, high, List.length_append, List.length_map] at h
        omega
      rw [appendBitmap_testBit_high _ _ _ _ (by omega), ih _ _ right,
        List.getElem_append_right bound]
      simp only [low, high, List.length_map, List.getElem_map, paletteWire_pull]

end Rubik.Cube.Slotnet61.Lookahead
