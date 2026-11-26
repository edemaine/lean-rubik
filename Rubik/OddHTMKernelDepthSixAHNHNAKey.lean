module

public import Rubik.OddHTMKernelFiveTurnRoster

/-! Identify AHNHNA as a selected coset whose first entry takes six turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192
attribute [local irreducible] canonicalJobs

def depthSixAHNHNABase : List (Fin 18) := [15, 10, 1, 10, 1, 15]

def depthSixAHNHNAKey : ValidJobKey := validWordKey (depthSixAHNHNABase.map turnAt)

theorem depthSixAHNHNAKey_mem : depthSixAHNHNAKey ∈ keysBeyondFiveTurnRoster := by
  refine Finset.mem_sdiff.mpr ⟨canonical_of_record (w := depthSixAHNHNABase) (by decide +kernel), ?_⟩
  intro shorter
  have ranked := (Finset.mem_filter.mp shorter).2
  have address : depthSixAHNHNAKey.rank.val = 34 :=
    rank_of_checked_address (w := depthSixAHNHNABase) (by decide +kernel)
  rw [address] at ranked
  exact (by decide +kernel : 34 ∉ fiveTurnRosterRanks) ranked

end Rubik.Cube.Odd.HTM.KernelCover
