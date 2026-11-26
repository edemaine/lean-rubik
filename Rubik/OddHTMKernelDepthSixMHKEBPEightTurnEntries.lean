module

public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnEntryCheck0
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnEntryCheck1
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnEntryCheck2
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

private theorem mhkebpEightTurnEntryPage_checked (b : Fin 11) : checkMHKEBPEightTurnEntryPage b = true := by
  fin_cases b
  · exact mhkebpEightTurnEntryPage0_checked
  · exact mhkebpEightTurnEntryPage1_checked
  · exact mhkebpEightTurnEntryPage2_checked
  · exact mhkebpEightTurnEntryPage3_checked
  · exact mhkebpEightTurnEntryPage4_checked
  · exact mhkebpEightTurnEntryPage5_checked
  · exact mhkebpEightTurnEntryPage6_checked
  · exact mhkebpEightTurnEntryPage7_checked
  · exact mhkebpEightTurnEntryPage8_checked
  · exact mhkebpEightTurnEntryPage9_checked
  · exact mhkebpEightTurnEntryPage10_checked

theorem depthSixMHKEBPEightTurnEntryGeometry_checked (j : Fin 352) :
    (depthSixMHKEBPEightTurnEntryGeometry j).check depthSixMHKEBPBase 6 8 = true := by
  let b : Fin 11 := ⟨j.val / 32, by have := j.isLt; omega⟩
  let i : Fin 32 := ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩
  have eq : depthSixMHKEBPEightTurnEntrySlot b i = j := Fin.ext (Nat.div_add_mod _ _)
  have checked := List.all_eq_true.mp (mhkebpEightTurnEntryPage_checked b) i (List.mem_finRange i)
  rwa [eq] at checked

def depthSixMHKEBPEightTurnEntry (j : Fin 352) : CosetEntryWord := (depthSixMHKEBPEightTurnEntryGeometry j).entry

def depthSixMHKEBPEightTurnEntryCorners (j : Fin 352) : Vector (Fin 8) 8 := (depthSixMHKEBPEightTurnEntryGeometry j).cornerImage

def depthSixMHKEBPEightTurnEntryMiddle (j : Fin 352) : Fin 24 → Fin 24 := (depthSixMHKEBPEightTurnEntryGeometry j).middlePull

def depthSixMHKEBPEightTurnEntryRoute (j : Fin 352) : RawColumnRoute := (depthSixMHKEBPEightTurnEntryGeometry j).edgeRoute

def depthSixMHKEBPEightTurnRadius (j : Fin 352) : Nat := 20 - (depthSixMHKEBPEightTurnEntry j).moves.length

theorem depthSixMHKEBPEightTurnEntry_fit (j : Fin 352) :
    (depthSixMHKEBPEightTurnEntry j).moves.length + depthSixMHKEBPEightTurnRadius j ≤ 20 := by
  have bounds := CosetEntryGeometry.length_bounds (depthSixMHKEBPEightTurnEntryGeometry_checked j)
  change 6 ≤ (depthSixMHKEBPEightTurnEntry j).moves.length ∧ (depthSixMHKEBPEightTurnEntry j).moves.length ≤ 8 at bounds
  unfold depthSixMHKEBPEightTurnRadius
  omega

theorem depthSixMHKEBPEightTurnRadius_cases (j : Fin 352) :
    depthSixMHKEBPEightTurnRadius j = 12 ∨
      depthSixMHKEBPEightTurnRadius j = 13 ∨ depthSixMHKEBPEightTurnRadius j = 14 := by
  have bounds := CosetEntryGeometry.length_bounds (depthSixMHKEBPEightTurnEntryGeometry_checked j)
  change 6 ≤ (depthSixMHKEBPEightTurnEntry j).moves.length ∧ (depthSixMHKEBPEightTurnEntry j).moves.length ≤ 8 at bounds
  unfold depthSixMHKEBPEightTurnRadius
  omega

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
