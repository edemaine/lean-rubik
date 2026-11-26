module

public import Rubik.OddHTMKernelFiveTurnRoster

/-! Identify ADMPGJ as a selected coset whose first entry takes six turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192
attribute [local irreducible] canonicalJobs

def depthSixADMPGJBase : List (Fin 18) := [0, 3, 12, 15, 6, 9]

def depthSixADMPGJCanonicalWord : List (Fin 18) := [12, 15, 5, 2, 6, 9]

def depthSixADMPGJKey : ValidJobKey := validWordKey (depthSixADMPGJCanonicalWord.map turnAt)

theorem depthSixADMPGJKey_mem : depthSixADMPGJKey ∈ keysBeyondFiveTurnRoster := by
  refine Finset.mem_sdiff.mpr ⟨canonical_of_record (w := depthSixADMPGJCanonicalWord) (by decide +kernel), ?_⟩
  intro shorter
  have ranked := (Finset.mem_filter.mp shorter).2
  have address : depthSixADMPGJKey.rank.val = 1407504992 :=
    rank_of_checked_address (w := depthSixADMPGJCanonicalWord) (by decide +kernel)
  rw [address] at ranked
  exact (by decide +kernel : 1407504992 ∉ fiveTurnRosterRanks) ranked

end Rubik.Cube.Odd.HTM.KernelCover
