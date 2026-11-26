module

public import Rubik.OddHTMKernelSixTurnCoverExtension

/-! Locate ADMBHO in the exact-six canonical case roster. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192
attribute [local irreducible] canonicalJobs sixTurnRosterKeys

def depthSixADMBHOBase : List (Fin 18) := [0, 3, 12, 1, 7, 14]

def depthSixADMBHOKey : ValidJobKey := validWordKey (depthSixADMBHOBase.map turnAt)

theorem depthSixADMBHOKey_rank : depthSixADMBHOKey.rank.val = 1409950058 :=
  rank_of_checked_address (w := depthSixADMBHOBase) (by decide +kernel)

theorem depthSixADMBHOKey_mem_remaining : depthSixADMBHOKey ∈ remainingExactSixTurnCases := by
  refine mem_remainingExactSixTurnCases_of_word (depthSixADMBHOBase.map turnAt) (by decide) ?_ (by decide +kernel)
  refine Finset.mem_sdiff.mpr ⟨canonical_of_record (w := depthSixADMBHOBase) (by decide +kernel), ?_⟩
  intro shorter
  have ranked := (Finset.mem_filter.mp shorter).2
  change depthSixADMBHOKey.rank.val ∈ fiveTurnRosterRanks at ranked
  rw [depthSixADMBHOKey_rank] at ranked
  exact (by decide +kernel : 1409950058 ∉ fiveTurnRosterRanks) ranked

end Rubik.Cube.Odd.HTM.KernelCover
