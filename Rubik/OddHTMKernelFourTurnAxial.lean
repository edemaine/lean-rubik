module

public import Rubik.OddHTMKernelFourTurnAxialPart0
public import Rubik.OddHTMKernelFourTurnAxialPart1
public import Rubik.OddHTMKernelFourTurnAxialPart2
public import Rubik.OddHTMKernelFourTurnAxialPart3
public import Rubik.OddHTMKernelFourTurnAxialPart4
public import Rubik.OddHTMKernelFourTurnAxialPart5
public import Rubik.OddHTMKernelFourTurnAxialPart6
public import Rubik.OddHTMKernelFourTurnAxialPart7
public import Rubik.OddHTMKernelFourTurnAxialPart8
public import Rubik.OddHTMKernelFourTurnAxialPart9
public import Rubik.OddHTMKernelFourTurnAxialPart10
public import Rubik.OddHTMKernelFourTurnAxialPart11
public import Rubik.OddHTMKernelFourTurnAxialPart12
public import Rubik.OddHTMKernelFourTurnAxialPart13
public import Rubik.OddHTMKernelFourTurnAxialPart14
public import Rubik.OddHTMKernelFourTurnAxialPart15
public import Rubik.OddHTMKernelFourTurnAxialPart16
public import Rubik.OddHTMKernelFourTurnAxialPart17
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem fourTurnAxialRecords_checked : fourTurnAxialRecords.all
    (fun (rank, word) => recordedJobAddress (recordedWordKey word) == rank) = true := by
  decide +kernel

private theorem fourTurnAxialRanks_sound (r : Nat) (mem : r ∈ fourTurnAxialRanks) :
    ∃ v ∈ fourTurnAxialWords, recordedJobAddress (recordedWordKey v) = r := by
  obtain ⟨⟨rank, word⟩, used, eq⟩ := List.mem_map.mp mem
  have check := List.all_eq_true.mp fourTurnAxialRecords_checked (rank, word) used
  exact ⟨word, List.mem_map_of_mem used, (beq_iff_eq.mp check).trans eq⟩

private theorem axialEmptyHint_checked : checkAxialPrefixHint fourTurnAxialRanks [] axialEmptyHint = true := by
  decide +kernel

private theorem axialFirstHint_checked : checkAxialPrefixHint fourTurnAxialRanks [0] axialFirstHint = true := by
  decide +kernel

private theorem axialSecondHints_checked : (List.finRange 18).all (fun a =>
    checkAxialPrefixHint fourTurnAxialRanks [0,a] (fourTurnAxialHintAt axialSecondHints a)) = true := by
  decide +kernel

private theorem axialThirdHints_checked (a : Fin 18) : checkAxialThirdHints a = true := by
  fin_cases a <;> decide +kernel

private theorem axialFourthHints_checked (a b : Fin 18) : checkAxialFourthHints a b = true := by
  fin_cases a
  · exact axialFourthHints0_checked b
  · exact axialFourthHints1_checked b
  · exact axialFourthHints2_checked b
  · exact axialFourthHints3_checked b
  · exact axialFourthHints4_checked b
  · exact axialFourthHints5_checked b
  · exact axialFourthHints6_checked b
  · exact axialFourthHints7_checked b
  · exact axialFourthHints8_checked b
  · exact axialFourthHints9_checked b
  · exact axialFourthHints10_checked b
  · exact axialFourthHints11_checked b
  · exact axialFourthHints12_checked b
  · exact axialFourthHints13_checked b
  · exact axialFourthHints14_checked b
  · exact axialFourthHints15_checked b
  · exact axialFourthHints16_checked b
  · exact axialFourthHints17_checked b

private theorem axialStartedHints_checked (tail : List (Fin 18)) (length : tail.length < 4) :
    ∃ code, checkAxialPrefixHint fourTurnAxialRanks (0 :: tail) code = true := by
  rcases tail with _ | ⟨a, tail⟩
  · exact ⟨_, axialFirstHint_checked⟩
  rcases tail with _ | ⟨b, tail⟩
  · exact ⟨_, List.all_eq_true.mp axialSecondHints_checked a (List.mem_finRange a)⟩
  rcases tail with _ | ⟨c, tail⟩
  · exact ⟨_, List.all_eq_true.mp (axialThirdHints_checked a) b (List.mem_finRange b)⟩
  rcases tail with _ | ⟨d, tail⟩
  · exact ⟨_, List.all_eq_true.mp (axialFourthHints_checked a b) c (List.mem_finRange c)⟩
  · simp only [List.length_cons] at length
    omega

theorem fourTurnAxialWords_sound (w : List Turn) (length : w.length ≤ 4) :
    ∃ v ∈ fourTurnAxialWords, ∃ s ∈ axialSymmetries,
      jobKey (v.map turnAt) = axialJobKey s (jobKey w).1 (jobKey w).2 :=
  axialPrefixes_of_normalized_hints (depth := 4) fourTurnAxialRanks_sound
    ⟨axialEmptyHint, axialEmptyHint_checked⟩ axialStartedHints_checked w length

end Rubik.Cube.Odd.HTM.KernelCover
