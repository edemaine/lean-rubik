module

public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart0
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart1
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart2
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart3
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart4
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart5
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart6
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart7
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart8
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart9
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart10
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart11
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart12
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart13
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart14
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart15
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart16
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart17
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart18
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart19
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart20
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart21
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart22
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart23
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart24
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart25
public import Rubik.OddHTMKernelDepthFiveSeedRowsMDMLMPart26
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart0
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart1
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart2
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart3
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart4
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart5
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart6
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart7
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart8
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart9
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart10
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart11
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart12
public import Rubik.OddHTMKernelDepthFiveSeedRowsAPCQIPart13
public import Rubik.OddHTMKernelDepthFiveMDMLMRepairs
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairs
public import Rubik.OddHTMRoutedPhase18Seeds
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-! Direct coverage of the five-turn coset rows that land on a certified subgroup seed. -/

def depthFiveMDMLMSeedRows : List (Fin 40320 × CosetRowSource 8 24) :=
  depthFiveMDMLMSeedRows0 ++
  depthFiveMDMLMSeedRows1 ++
  depthFiveMDMLMSeedRows2 ++
  depthFiveMDMLMSeedRows3 ++
  depthFiveMDMLMSeedRows4 ++
  depthFiveMDMLMSeedRows5 ++
  depthFiveMDMLMSeedRows6 ++
  depthFiveMDMLMSeedRows7 ++
  depthFiveMDMLMSeedRows8 ++
  depthFiveMDMLMSeedRows9 ++
  depthFiveMDMLMSeedRows10 ++
  depthFiveMDMLMSeedRows11 ++
  depthFiveMDMLMSeedRows12 ++
  depthFiveMDMLMSeedRows13 ++
  depthFiveMDMLMSeedRows14 ++
  depthFiveMDMLMSeedRows15 ++
  depthFiveMDMLMSeedRows16 ++
  depthFiveMDMLMSeedRows17 ++
  depthFiveMDMLMSeedRows18 ++
  depthFiveMDMLMSeedRows19 ++
  depthFiveMDMLMSeedRows20 ++
  depthFiveMDMLMSeedRows21 ++
  depthFiveMDMLMSeedRows22 ++
  depthFiveMDMLMSeedRows23 ++
  depthFiveMDMLMSeedRows24 ++
  depthFiveMDMLMSeedRows25 ++
  depthFiveMDMLMSeedRows26

private theorem depthFiveMDMLMSeedRows_checked :
    depthFiveMDMLMSeedRows.all (fun (c,r) => r.check (depthFiveMDMLMEntry) phase18Seed 20 c) = true := by
  simp only [depthFiveMDMLMSeedRows, List.all_append, Bool.and_self,
    depthFiveMDMLMSeedRows0_checked,
    depthFiveMDMLMSeedRows1_checked,
    depthFiveMDMLMSeedRows2_checked,
    depthFiveMDMLMSeedRows3_checked,
    depthFiveMDMLMSeedRows4_checked,
    depthFiveMDMLMSeedRows5_checked,
    depthFiveMDMLMSeedRows6_checked,
    depthFiveMDMLMSeedRows7_checked,
    depthFiveMDMLMSeedRows8_checked,
    depthFiveMDMLMSeedRows9_checked,
    depthFiveMDMLMSeedRows10_checked,
    depthFiveMDMLMSeedRows11_checked,
    depthFiveMDMLMSeedRows12_checked,
    depthFiveMDMLMSeedRows13_checked,
    depthFiveMDMLMSeedRows14_checked,
    depthFiveMDMLMSeedRows15_checked,
    depthFiveMDMLMSeedRows16_checked,
    depthFiveMDMLMSeedRows17_checked,
    depthFiveMDMLMSeedRows18_checked,
    depthFiveMDMLMSeedRows19_checked,
    depthFiveMDMLMSeedRows20_checked,
    depthFiveMDMLMSeedRows21_checked,
    depthFiveMDMLMSeedRows22_checked,
    depthFiveMDMLMSeedRows23_checked,
    depthFiveMDMLMSeedRows24_checked,
    depthFiveMDMLMSeedRows25_checked,
    depthFiveMDMLMSeedRows26_checked]

def depthFiveMDMLMSeedCorners : Finset (Fin 40320) :=
  (depthFiveMDMLMSeedRows.map Prod.fst).toFinset

theorem depthFiveMDMLMSeedCorners_card : depthFiveMDMLMSeedCorners.card = 3382 := by
  have sorted : (depthFiveMDMLMSeedRows.map Prod.fst).IsChain (· < ·) := by decide +kernel
  have distinct := (List.isChain_iff_pairwise.mp sorted).imp (fun h => ne_of_lt h)
  rw [depthFiveMDMLMSeedCorners, List.toFinset_card_of_nodup distinct]
  rfl

def depthFiveAPCQISeedRows : List (Fin 40320 × CosetRowSource 13 24) :=
  depthFiveAPCQISeedRows0 ++
  depthFiveAPCQISeedRows1 ++
  depthFiveAPCQISeedRows2 ++
  depthFiveAPCQISeedRows3 ++
  depthFiveAPCQISeedRows4 ++
  depthFiveAPCQISeedRows5 ++
  depthFiveAPCQISeedRows6 ++
  depthFiveAPCQISeedRows7 ++
  depthFiveAPCQISeedRows8 ++
  depthFiveAPCQISeedRows9 ++
  depthFiveAPCQISeedRows10 ++
  depthFiveAPCQISeedRows11 ++
  depthFiveAPCQISeedRows12 ++
  depthFiveAPCQISeedRows13

private theorem depthFiveAPCQISeedRows_checked :
    depthFiveAPCQISeedRows.all (fun (c,r) => r.check (depthFiveAPCQIEntry 0) phase18Seed 20 c) = true := by
  simp only [depthFiveAPCQISeedRows, List.all_append, Bool.and_self,
    depthFiveAPCQISeedRows0_checked,
    depthFiveAPCQISeedRows1_checked,
    depthFiveAPCQISeedRows2_checked,
    depthFiveAPCQISeedRows3_checked,
    depthFiveAPCQISeedRows4_checked,
    depthFiveAPCQISeedRows5_checked,
    depthFiveAPCQISeedRows6_checked,
    depthFiveAPCQISeedRows7_checked,
    depthFiveAPCQISeedRows8_checked,
    depthFiveAPCQISeedRows9_checked,
    depthFiveAPCQISeedRows10_checked,
    depthFiveAPCQISeedRows11_checked,
    depthFiveAPCQISeedRows12_checked,
    depthFiveAPCQISeedRows13_checked]

def depthFiveAPCQISeedCorners : Finset (Fin 40320) :=
  (depthFiveAPCQISeedRows.map Prod.fst).toFinset

theorem depthFiveAPCQISeedCorners_card : depthFiveAPCQISeedCorners.card = 1739 := by
  have sorted : (depthFiveAPCQISeedRows.map Prod.fst).IsChain (· < ·) := by decide +kernel
  have distinct := (List.isChain_iff_pairwise.mp sorted).imp (fun h => ne_of_lt h)
  rw [depthFiveAPCQISeedCorners, List.toFinset_card_of_nodup distinct]
  rfl

theorem depthFiveMDMLMSeedRows_sound {c : Fin 40320} (member : c ∈ depthFiveMDMLMSeedCorners) :
    CosetRowSound (eval action (depthFiveMDMLMBase.map turnAt)) 20 c physicalBits := by
  obtain ⟨⟨d,row⟩, used, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  change d = c at eq
  subst d
  have h := List.all_eq_true.mp depthFiveMDMLMSeedRows_checked (c,row) used
  exact CosetRowSource.sound (depthFiveMDMLMEntry_checked row.entry) (phase18Seeds_sound row.seed) h

theorem depthFiveAPCQISeedRows_sound (i : Fin 5) {c : Fin 40320}
    (member : c ∈ depthFiveAPCQISeedCorners) :
    CosetRowSound (eval action ((depthFiveAPCQIBase i).map turnAt)) 20 c physicalBits := by
  obtain ⟨⟨d,row⟩, used, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  change d = c at eq
  subst d
  have h := List.all_eq_true.mp depthFiveAPCQISeedRows_checked (c,row) used
  have check : row.check (depthFiveAPCQIEntry i) phase18Seed 20 c = true :=
    (depthFiveAPCQI_seed_check_eq i c row).trans h
  exact CosetRowSource.sound (depthFiveAPCQIEntry_checked i row.entry) (phase18Seeds_sound row.seed) check

theorem depthFiveMDMLM_solved_of_remaining_columns {columns : Fin 40320 → Nat}
    (shared : ∀ c ∉ depthFiveMDMLMSeedCorners,
      RawCosetColumnSound (eval action (depthFiveMDMLMBase.map turnAt)) 20 c (columns c))
    (covered : ∀ c ∉ depthFiveMDMLMSeedCorners,
      columns c ||| rawColumnHoleMask (depthFiveMDMLMRowHoles c) = rawFullColumns)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action (depthFiveMDMLMBase.map turnAt))) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFiveMDMLMBase _ reachable phase
  intro c
  by_cases seeded : c ∈ depthFiveMDMLMSeedCorners
  · exact depthFiveMDMLMSeedRows_sound seeded
  · exact (shared c seeded).with_holes (depthFiveMDMLMRepairRows_sound c) (covered c seeded)

theorem depthFiveAPCQI_solved_of_remaining_rows (i : Fin 5)
    (rows : ∀ c ∉ depthFiveAPCQISeedCorners,
      CosetRowSound (eval action ((depthFiveAPCQIBase i).map turnAt)) 20 c
        (physicalBits ^^^ depthFiveAPCQIHoles c))
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action ((depthFiveAPCQIBase i).map turnAt))) : SolvedBy 20 g := by
  apply depthFiveAPCQI_solved_of_rows i _ reachable phase
  intro c
  by_cases seeded : c ∈ depthFiveAPCQISeedCorners
  · intro q hc _
    exact depthFiveAPCQISeedRows_sound i seeded q hc (physicalBits_marked _ _)
  · exact rows c seeded

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
