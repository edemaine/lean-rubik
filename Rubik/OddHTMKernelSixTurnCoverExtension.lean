module

public import Rubik.OddHTMKernelSixTurnCaseCounts
public import Rubik.OddHTMKernelDepthSixADMPGJKey
public import Rubik.OddHTMKernelDepthSixAHNHNAKey
public import Rubik.OddHTMKernelDepthSixMHKEBPKey

/-! Add checked families to the exact-six case cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

attribute [local irreducible] canonicalJobs fiveTurnRosterKeys sixTurnRosterKeys

theorem mem_remainingExactSixTurnCases_of_word (w : List Turn) (length : w.length ≤ 6)
    (entry : validWordKey w ∈ keysBeyondFiveTurnRoster)
    (different : validWordKey w ≠ depthSixADMPADKey) :
    validWordKey w ∈ remainingExactSixTurnCases := by
  obtain ⟨canonical, noShorter⟩ := Finset.mem_sdiff.mp entry
  have six := (mem_sixTurnRosterKeys_iff _).mpr ⟨canonical, w, length, rfl⟩
  exact Finset.mem_erase.mpr ⟨different, Finset.mem_sdiff.mpr ⟨six, noShorter⟩⟩

set_option maxRecDepth 8192 in
theorem depthSixADMPGJKey_mem_remaining : depthSixADMPGJKey ∈ remainingExactSixTurnCases :=
  mem_remainingExactSixTurnCases_of_word (depthSixADMPGJCanonicalWord.map turnAt) (by decide)
    depthSixADMPGJKey_mem (by decide +kernel)

set_option maxRecDepth 8192 in
theorem depthSixAHNHNAKey_mem_remaining : depthSixAHNHNAKey ∈ remainingExactSixTurnCases :=
  mem_remainingExactSixTurnCases_of_word (depthSixAHNHNABase.map turnAt) (by decide)
    depthSixAHNHNAKey_mem (by decide +kernel)

set_option maxRecDepth 8192 in
theorem depthSixMHKEBPKey_mem_remaining : depthSixMHKEBPKey ∈ remainingExactSixTurnCases :=
  mem_remainingExactSixTurnCases_of_word (depthSixMHKEBPBase.map turnAt) (by decide)
    depthSixMHKEBPKey_mem (by decide +kernel)

theorem solve_remainingExactSixTurnCases_of_family (covered : Finset ValidJobKey)
    (checked : ∀ w : List Turn, validWordKey w ∈ covered → SolvedBy 20 (eval action w))
    (remaining : ∀ w : List Turn, validWordKey w ∈ remainingExactSixTurnCases \ covered →
      SolvedBy 20 (eval action w))
    (w : List Turn) (member : validWordKey w ∈ remainingExactSixTurnCases) :
    SolvedBy 20 (eval action w) := by
  by_cases proved : validWordKey w ∈ covered
  · exact checked w proved
  · exact remaining w (Finset.mem_sdiff.mpr ⟨member, proved⟩)

end Rubik.Cube.Odd.HTM.KernelCover
