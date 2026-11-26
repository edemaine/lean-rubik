module

public import Rubik.OddHTMKernelFiveTurnRoster

/-! Identify MHKEBP as a selected coset whose first entry takes six turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192
attribute [local irreducible] canonicalJobs

def depthSixMHKEBPBase : List (Fin 18) := [12, 7, 10, 4, 1, 15]

def depthSixMHKEBPKey : ValidJobKey := validWordKey (depthSixMHKEBPBase.map turnAt)

theorem depthSixMHKEBPKey_mem : depthSixMHKEBPKey ∈ keysBeyondFiveTurnRoster := by
  refine Finset.mem_sdiff.mpr ⟨canonical_of_record (w := depthSixMHKEBPBase) (by decide +kernel), ?_⟩
  intro shorter
  have ranked := (Finset.mem_filter.mp shorter).2
  have address : depthSixMHKEBPKey.rank.val = 1186 :=
    rank_of_checked_address (w := depthSixMHKEBPBase) (by decide +kernel)
  rw [address] at ranked
  exact (by decide +kernel : 1186 ∉ fiveTurnRosterRanks) ranked

end Rubik.Cube.Odd.HTM.KernelCover
