module

public import Rubik.Slotnet61LookaheadPaletteColumns
public import Rubik.PackedBitCount
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! An equality query on the backward columns is a conjunction of bitmaps.
Counting its set bits returns the multiplicity, including coincident routes. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

/-- Mark the rows whose group and palette flags both agree with the query. -/
def paletteMatchBitmap (width : Nat) (column : Bool → Fin 24 → Nat) (x : PaletteState) : Nat :=
  let mask := (1 <<< width) - 1
  ([false, true].flatMap fun color => (List.finRange 24).map fun wire => (color, wire)).foldr
    (fun (color, wire) bits =>
      bits &&& (if paletteWire color wire x then column color wire else mask ^^^ column color wire))
    mask

theorem paletteMatchBitmap_testBit (stages : List (SwapOptions 24))
    (column : Bool → Fin 24 → Nat)
    (checked : ∀ color wire, column color wire = paletteColumn color stages wire)
    (x : PaletteState) (lane : Nat) (h : lane < (paletteOccurrences stages).length) :
    (paletteMatchBitmap (paletteOccurrences stages).length column x).testBit lane =
      decide ((paletteOccurrences stages)[lane] = x) := by
  let y := (paletteOccurrences stages)[lane]
  let mask := (1 <<< (paletteOccurrences stages).length) - 1
  let positions := [false, true].flatMap fun color => (List.finRange 24).map fun wire => (color, wire)
  have hm : mask.testBit lane = true := by
    simp only [mask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true h]
  have read (ps : List (Bool × Fin 24)) :
      (ps.foldr (fun (color, wire) bits =>
        bits &&& (if paletteWire color wire x then column color wire else mask ^^^ column color wire))
        mask).testBit lane = true ↔ ∀ p ∈ ps, paletteWire p.1 p.2 y = paletteWire p.1 p.2 x := by
    induction ps with
    | nil => simp [hm]
    | cons p ps ih =>
      obtain ⟨color, wire⟩ := p
      have col : (column color wire).testBit lane = paletteWire color wire y :=
        (congrArg (fun n : Nat => n.testBit lane) (checked color wire)).trans
          (paletteColumn_testBit color stages wire lane h)
      simp only [List.foldr_cons, Nat.testBit_and, Bool.and_eq_true, ih]
      have here :
          (if paletteWire color wire x then column color wire else mask ^^^ column color wire).testBit lane =
            true ↔ paletteWire color wire y = paletteWire color wire x := by
        cases flag : paletteWire color wire x <;>
          simp [col, Nat.testBit_xor, hm]
      rw [here]
      simp only [List.forall_mem_cons]
      exact and_comm
  apply Bool.eq_iff_iff.mpr
  change _ ↔ decide (y = x) = true
  rw [decide_eq_true_eq]
  change (positions.foldr (fun (color, wire) bits =>
      bits &&& (if paletteWire color wire x then column color wire else mask ^^^ column color wire))
    mask).testBit lane = true ↔ y = x
  rw [read positions]
  constructor
  · intro bits
    apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    · exact bits (false, ⟨i, hi⟩) (by simp [positions])
    · exact bits (true, ⟨i, hi⟩) (by simp [positions])
  · rintro rfl p _
    rfl

/-- Query an entire certified checkpoint for the exact continuation count. -/
theorem paletteCountFromColumns (stages : List (SwapOptions 24))
    (column : Bool → Fin 24 → Nat)
    (checked : ∀ color wire, column color wire = paletteColumn color stages wire)
    (x : PaletteState) :
    countSetBits (6 * 2 ^ stages.length) (paletteMatchBitmap (6 * 2 ^ stages.length) column x) =
      continuationCount firstPaletteTerminal (stages.map paletteStep) x := by
  rw [← paletteOccurrences_length, ← paletteOccurrences_count]
  let rows := paletteOccurrences stages
  let flags := paletteMatchBitmap rows.length column x
  have hrows : ((List.finRange rows.length).map rows.get) = rows := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  calc
    countSetBits rows.length flags = ((List.finRange rows.length).map rows.get).count x := by
      unfold countSetBits
      rw [show List.range rows.length = (List.finRange rows.length).map Fin.val by simp,
        List.countP_map, List.count_eq_countP, List.countP_map]
      apply List.countP_congr
      intro i _
      dsimp only [Function.comp_apply]
      rw [paletteMatchBitmap_testBit stages column checked x i.val i.isLt]
      simp only [List.get_eq_getElem, beq_iff_eq, decide_eq_true_eq]
      rfl
    _ = rows.count x := by rw [hrows]

/-- The query counts words on the original coloring, even when two words
act identically on its group and palette flags. -/
theorem paletteColumn_counts_words (stages : List (SwapOptions 24))
    (column : Bool → Fin 24 → Nat)
    (checked : ∀ color wire, column color wire = paletteColumn color stages wire)
    (input : Fin 24 → Color) :
    ∃ words : Finset (List Bool),
      (∀ word, word ∈ words ↔ word.length = stages.length ∧
        firstPaletteTerminal
          (firstPaletteState (eval colorSwap (chosenSwaps stages word) input)) = true) ∧
      words.card = countSetBits (6 * 2 ^ stages.length)
        (paletteMatchBitmap (6 * 2 ^ stages.length) column (firstPaletteState input)) := by
  obtain ⟨words, mem, count⟩ := paletteSparseBackward_counts_words stages input
  refine ⟨words, mem, ?_⟩
  rw [count, paletteSparseBackward_sound, paletteCountFromColumns _ _ checked]

end Rubik.Cube.Slotnet61.Lookahead
