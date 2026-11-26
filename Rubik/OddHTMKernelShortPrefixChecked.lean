module

public import Rubik.OddHTMKernelShortPrefixRoster
public import Rubik.OddHTMKernelPhase17ColumnChecked
public import Rubik.OddHTMKernelAPrefixShortCover
public import Rubik.OddHTMKernelAGPrefixHoleRepairs
public import Rubik.OddHTMKernelAMPrefixRepairs
public import Rubik.OddHTMKernelAHPrefixRepairs
public import Rubik.OddHTMKernelANPrefixRepairs
import Mathlib.Tactic

/-! Combine the twenty-turn solutions for the short keys and the four prefix families. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192

theorem solvedBy_twenty_of_short_or_prefix_canonical_key (w : List Turn)
    (member : validWordKey w ∈ shortAndPrefixCanonicalKeys) : SolvedBy 20 (eval action w) := by
  simp only [shortAndPrefixCanonicalKeys, Finset.mem_union, or_assoc] at member
  rcases member with short | ag | am | ah | an
  · exact shortCanonicalKeys_solved phase17Ball_of_saved_columns w short
  · exact agPrefixCanonicalKeys_solved
      (fun _ reachable phase => agPrefix_solved_from_masked_rows aPrefix_masked_rows reachable phase) w ag
  · exact amPrefixCanonicalKeys_solved
      (fun _ reachable phase => amPrefix_solved_from_masked_rows aPrefix_masked_rows reachable phase) w am
  · exact ahPrefixCanonicalKeys_solved
      (fun _ reachable phase => ahPrefix_solved_from_masked_rows aPrefix_masked_rows reachable phase) w ah
  · exact anPrefixCanonicalKeys_solved
      (fun _ reachable phase => anPrefix_solved_from_masked_rows aPrefix_masked_rows reachable phase) w an

end Rubik.Cube.Odd.HTM.KernelCover
