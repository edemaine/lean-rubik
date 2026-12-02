module

public import Rubik.Slotnet61LookaheadPacked
public import Rubik.PackedFieldPerm
import Mathlib.Tactic

/-! Strict packed replay shares each computed bitmap between subsequent swaps. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Rubik.PackedDigits

def playBlocksStrict {n : Nat} (width : Nat) : List (Fin n × Fin n) → Nat → Nat
  | [], bits => bits
  | (a, b) :: swaps, bits =>
    forceNat (blockSwap width a.val b.val bits) (playBlocksStrict width swaps)

theorem playBlocksStrict_eq {n : Nat} (width : Nat) (swaps : List (Fin n × Fin n)) (bits : Nat) :
    playBlocksStrict width swaps bits = playBlocks width swaps bits := by
  induction swaps generalizing bits with
  | nil => rfl
  | cons swap swaps ih =>
    obtain ⟨a, b⟩ := swap
    simp only [playBlocksStrict, forceNat_eq, ih, playBlocks, List.foldl_cons]

private theorem repeatBlock_zero (width n : Nat) : repeatBlock width 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatBlock, ih, placeBlock]

def applyPackedStageStrict {n : Nat} (width : Nat) (stage : SwapOptions n) (act bits : Nat) : Nat :=
  if act = 0 then playBlocksStrict width (stage false) bits else
    forceNat (playBlocksStrict width (stage false) bits) fun off =>
    forceNat (playBlocksStrict width (stage true) bits) fun on =>
      selectPlane (repeatBlock width act n) off on

theorem applyPackedStageStrict_eq {n : Nat} (width : Nat)
    (stage : SwapOptions n) (act bits : Nat) :
    applyPackedStageStrict width stage act bits = applyPackedStage width stage act bits := by
  simp only [applyPackedStageStrict, forceNat_eq, playBlocksStrict_eq, applyPackedStage]
  split
  · rename_i h
    simp [h, repeatBlock_zero, selectPlane]
  · rfl

def runPackedStrict {n : Nat} (width : Nat) : List (SwapOptions n) → List Nat → Nat → Nat
  | s :: ss, a :: as, bits =>
    forceNat (applyPackedStageStrict width s a bits) (runPackedStrict width ss as)
  | _, _, bits => bits

theorem runPackedStrict_eq {n : Nat} (width : Nat) (stages : List (SwapOptions n))
    (acts : List Nat) (bits : Nat) :
    runPackedStrict width stages acts bits = runPacked width stages acts bits := by
  induction stages generalizing acts bits with
  | nil => rfl
  | cons s ss ih =>
    cases acts with
    | nil => rfl
    | cons a as =>
      simp only [runPackedStrict, forceNat_eq, applyPackedStageStrict_eq, ih, runPacked]

end Rubik.Cube.Slotnet61.Lookahead
