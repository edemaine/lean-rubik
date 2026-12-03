module

public import Rubik.Slotnet61LookaheadPackedPalette
public import Rubik.Slotnet61LookaheadEligibility
import all Rubik.Slotnet61LookaheadEligibility
import all Rubik.Slotnet61LookaheadFirstGoodPolicy
import Mathlib.Tactic

/-! The packed recurrence starts at the six exceptional first palettes. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open PackedPaletteWords PackedDigits

/-- Add unmarked most-significant wires. -/
def prependOther {n a b : Nat} (w : Word n a b) : (k : Nat) → Word (n + k) a b
  | 0 => w
  | k + 1 => (prependOther w k).other

/-- The six exceptional patterns on the eight marked wires. -/
def packedPaletteSeeds : List (Word 24 4 4) :=
  ([.second (.second (.second (.first (.second (.first (.first (.first .nil))))))),
    .second (.first (.second (.first (.second (.first (.first (.second .nil))))))),
    .second (.first (.first (.second (.first (.second (.first (.second .nil))))))),
    .first (.second (.second (.first (.second (.first (.second (.first .nil))))))),
    .first (.second (.first (.second (.first (.second (.second (.first .nil))))))),
    .first (.first (.first (.second (.first (.second (.second (.second .nil)))))))] :
      List (Word 8 4 4)).map (fun word => prependOther word 16)

def packedPaletteTerminal : List Nat :=
  [packedPaletteSeeds.foldr (fun word data => (1 <<< word.rank) ||| data) 0]

private theorem packedPaletteSeedMasks :
    packedPaletteSeeds.map (fun w => (w.mask true, w.mask false)) =
      [23, 86, 106, 149, 169, 232].map (fun p : Nat => (255#24, BitVec.ofNat 24 p)) := by
  decide +kernel

private theorem mem_packedPaletteSeeds (word : Word 24 4 4) :
    word ∈ packedPaletteSeeds ↔ firstPaletteTerminal (word.mask true, word.mask false) = true := by
  have actual : badPaletteMasks 0 = [23, 86, 106, 232, 169, 149] := by decide +kernel
  have sorted (n : Nat) : n ∈ ([23, 86, 106, 232, 169, 149] : List Nat) ↔
      n ∈ ([23, 86, 106, 149, 169, 232] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have maskMembership :
      (word.mask true, word.mask false) ∈ packedPaletteSeeds.map (fun w => (w.mask true, w.mask false)) ↔
        word ∈ packedPaletteSeeds := by
    constructor
    · intro h
      obtain ⟨w, hw, eq⟩ := List.mem_map.mp h
      simpa only [Word.mask_injective 24 4 4 eq] using hw
    · exact fun h => List.mem_map_of_mem h
  rw [← maskMembership, packedPaletteSeedMasks]
  simp only [firstPaletteTerminal, Bool.and_eq_true, beq_iff_eq, actual, List.contains_iff_mem,
    sorted, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨n, hn, h₁, h₂⟩
    have bound : n < 2 ^ 24 := by simp at hn; rcases hn with h | h | h | h | h | h <;> omega
    exact ⟨h₁.symm, by rw [← h₂, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]; exact hn⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨(word.mask false).toNat, h₂, h₁.symm, by simp⟩

theorem packedPaletteTerminal_sound (word : Word 24 4 4) :
    planeCount word.rank packedPaletteTerminal =
      (firstPaletteTerminal (word.mask true, word.mask false)).toNat := by
  have read (words : List (Word 24 4 4)) :
      (words.foldr (fun w data => (1 <<< w.rank) ||| data) 0).testBit word.rank = true ↔
        word ∈ words := by
    induction words with
    | nil => simp
    | cons w ws ih =>
      have one : ((1 : Nat) <<< w.rank).testBit word.rank = true ↔ word = w := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq,
          (Word.rank_injective 24 4 4).eq_iff]
        exact eq_comm
      simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, one, List.mem_cons]
  have bit := (read packedPaletteSeeds).trans (mem_packedPaletteSeeds word)
  simp only [packedPaletteTerminal, planeCount, Nat.mul_zero, Nat.add_zero]
  rw [Bool.eq_iff_iff.mpr bit]

/-- Run the two branch choices on both physical masks. -/
def physicalPaletteBranch (j : Fin 24) (bit : Bool) : Equiv.Perm (BitVec 24 × BitVec 24) :=
  let action := eval Network.bitSwap (split24[j] bit)
  action.prodCongr action

def packedPaletteBranches (j : Fin 24) : List Nat × List Nat :=
  ((adjacentSplitterBranch j false).map Fin.val, (adjacentSplitterBranch j true).map Fin.val)

theorem packedPaletteStages_sound (stages : List (Fin 24)) (word : Word 24 4 4) :
    planeCount word.rank
        (packedPaletteBackward 24 4 4 packedPaletteTerminal (stages.map packedPaletteBranches)) =
      continuationCount firstPaletteTerminal (stages.map physicalPaletteBranch)
        (word.mask true, word.mask false) := by
  induction stages generalizing word with
  | nil => exact packedPaletteTerminal_sound _
  | cons j later ih =>
    simp only [List.map_cons, packedPaletteBranches, packedPaletteBackward,
      packedPaletteStep_sound, ih, continuationCount]
    simp only [adjacentSplitterBranch_mask, physicalPaletteBranch, Equiv.prodCongr_apply]
    rfl

end Rubik.Cube.Slotnet61.Lookahead
