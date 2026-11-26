module

public import Rubik.OddHTMKernelFiveTurnRoster

/-! Identify ADMPAD as a selected coset whose first entry takes six turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192
attribute [local irreducible] canonicalJobs

def depthSixADMPADBase : List (Fin 18) := [0, 3, 12, 15, 0, 3]

def depthSixADMPADKey : ValidJobKey := validWordKey (depthSixADMPADBase.map turnAt)

theorem depthSixADMPADKey_mem : depthSixADMPADKey ∈ keysBeyondFiveTurnRoster := by
  refine Finset.mem_sdiff.mpr ⟨canonical_of_record (w := depthSixADMPADBase) (by decide +kernel), ?_⟩
  intro shorter
  have ranked := (Finset.mem_filter.mp shorter).2
  have address : depthSixADMPADKey.rank.val = 3951909 :=
    rank_of_checked_address (w := depthSixADMPADBase) (by decide +kernel)
  rw [address] at ranked
  exact (by decide +kernel : 3951909 ∉ fiveTurnRosterRanks) ranked

end Rubik.Cube.Odd.HTM.KernelCover
