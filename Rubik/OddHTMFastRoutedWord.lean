module

public import Rubik.OddHTMKernelCosetSolutionColumns
public import Rubik.OddHTMRoutedPhaseRawFastRoute
import Mathlib.Tactic

/-! Replay a packed sticker word using swaps on a single bitmap. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

open Network PairedBitmap.Routed

private theorem turnRoute_bounds (t : Fin 18) (s : BitRouteStage) (used : s ∈ turnRoute t) :
    s.lower <<< s.distance < 2 ^ 324 := by
  have checked : (turnRoute t).all (fun stage => decide (stage.lower <<< stage.distance < 2 ^ 324)) = true := by
    fin_cases t <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked s used)

def replayPackedPrefix : Nat → Nat → Nat → Nat
  | 0, _, images => images
  | n + 1, code, images =>
    let t := Fin.ofNat 18 (code % 32)
    applyLaneRoute (turnRoute t) (replayPackedPrefix n (code / 32) images)

def fastRoutedWordImages (n code : Nat) : Nat := replayPackedPrefix n code identityCode

theorem fastRoutedWordImages_eq (n code : Nat) : fastRoutedWordImages n code = routedWordImages n code := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih =>
    simp only [fastRoutedWordImages, replayPackedPrefix, routedWordImages] at ih ⊢
    rw [ih]
    exact applySingleRowRoute_eq (by decide : 0 < 324) _ (turnRoute_bounds _) _

/-- A fixed suffix can be evaluated once as a sticker permutation. -/
theorem replayPackedPrefix_append (n code : Nat) (suffix : List (Fin 18)) :
    replayPackedPrefix n code (fastRoutedWordImages suffix.length (encodeWord suffix)) =
      fastRoutedWordImages ((decodeWord n code ++ suffix).length) (encodeWord (decodeWord n code ++ suffix)) := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih =>
    let turn := Fin.ofNat 18 (code % 32)
    have bound : turn.val < 32 := turn.isLt.trans (by decide)
    change applyLaneRoute (turnRoute turn)
      (replayPackedPrefix n (code / 32) (fastRoutedWordImages suffix.length (encodeWord suffix))) =
        fastRoutedWordImages (turn :: (decodeWord n (code / 32) ++ suffix)).length
          (encodeWord (turn :: (decodeWord n (code / 32) ++ suffix)))
    simp only [fastRoutedWordImages, List.length_cons, encodeWord, replayPackedPrefix,
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide : 0 < 32),
      Nat.mod_eq_of_lt bound, Nat.div_eq_of_lt bound, Nat.zero_add, Fin.ofNat_val_eq_self]
    exact congrArg (applyLaneRoute (turnRoute turn)) (ih (code / 32))

end Rubik.Cube.Odd.HTM.WordCertificate

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

def CosetSolutionWord.checkFast (undoBase : List (Fin 18)) (budget : Nat) (word : CosetSolutionWord) : Bool :=
  let ending := fastRoutedWordImages undoBase.length (encodeWord undoBase)
  let images := replayPackedPrefix word.length word.code ending
  decide (word.length ≤ budget) && checkPhaseLabels images &&
    (packedPhaseRanks images == (word.position.1.val, word.position.2.1.val, word.position.2.2.val))

theorem CosetSolutionWord.checkFast_eq (undoBase : List (Fin 18)) (budget : Nat) :
    CosetSolutionWord.checkFast undoBase budget = CosetSolutionWord.check undoBase budget := by
  funext word
  simp only [CosetSolutionWord.checkFast, CosetSolutionWord.check, checkCosetSolutionWord]
  rw [replayPackedPrefix_append, fastRoutedWordImages_eq]

def CosetSolutionColumn.checkFast (undoBase : List (Fin 18)) (budget : Nat) (column : CosetSolutionColumn) : Bool :=
  (List.finRange 12).all fun m => (column.word m).checkFast undoBase budget

theorem CosetSolutionColumn.checkFast_eq (undoBase : List (Fin 18)) (budget : Nat) :
    CosetSolutionColumn.checkFast undoBase budget = CosetSolutionColumn.check undoBase budget := by
  funext column
  simp only [CosetSolutionColumn.checkFast, CosetSolutionColumn.check, CosetSolutionWord.checkFast_eq]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
