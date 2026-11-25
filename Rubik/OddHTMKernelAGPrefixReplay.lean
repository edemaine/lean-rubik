module

public import Rubik.OddHTMKernelAGPrefixRows
public import Rubik.OddHTMKernelCosetLanes
public import Rubik.OddHTMKernelAGPrefixOrigins
public import Rubik.OddHTMKernelCosetSourceCorners
import Mathlib.Tactic

/-! Replay the remaining AG rows using translated subgroup lanes and saved position words. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def agPrefixPartialEntries (i : Fin 1092) : List (Fin 110) :=
  (agPrefixPartialOrigins i).map Prod.fst

private theorem agPrefixEntry_fits (j : Fin 110) : (agPrefixEntry j).moves.length ≤ 18 := by
  fin_cases j <;> decide +kernel

def checkAGPrefixSeed (layers : Nat → Fin 40320 → SavedLanes) (i : Fin 496) : Bool :=
  packSavedLanes (layers (agPrefixSeed i).1 (agPrefixSeed i).2) == physicalBits

theorem checkAGPrefixSeed_sound (layers : Nat → Fin 40320 → SavedLanes)
    (sound : ∀ r c, RowSound r c (packSavedLanes (layers r c))) (i : Fin 496)
    (check : checkAGPrefixSeed layers i = true) :
    RowSound (agPrefixSeed i).1 (agPrefixSeed i).2 physicalBits :=
  beq_iff_eq.mp check ▸ sound _ _

noncomputable def agPrefixPartialProbes (layers : Nat → Fin 40320 → SavedLanes) (i : Fin 1092) :
    List (RowPull × SavedLanes) :=
  recordedCosetSources agPrefixEntry 18 layers (agPrefixPartialOrigins i)

noncomputable def checkAGPrefixPartial (layers : Nat → Fin 40320 → SavedLanes) (i : Fin 1092) : Bool :=
  let corner := agPrefixPartialCorner i
  checkCosetSourceCorners agPrefixEntry corner (agPrefixPartialOrigins i) &&
    checkCosetLanes (CosetSolutionWord.rows agPrefixPointWords corner) (agPrefixPartialProbes layers i)

theorem checkAGPrefixPartial_sound (layers : Nat → Fin 40320 → SavedLanes)
    (sound : ∀ r c, RowSound r c (packSavedLanes (layers r c))) (i : Fin 1092)
    (check : checkAGPrefixPartial layers i = true) :
    CosetRowSound (eval action (agPrefix.map turnAt)) 18 (agPrefixPartialCorner i) physicalBits := by
  obtain ⟨origins, coverage⟩ := Bool.and_eq_true_iff.mp check
  apply CosetRowSound.of_checked_lanes_with_points (agPrefixPointRows_sound _) _ coverage
  exact recordedCosetSources_sound sound agPrefixEntry_checked agPrefixEntry_fits origins

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
