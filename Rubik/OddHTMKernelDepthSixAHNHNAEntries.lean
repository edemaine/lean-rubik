module

public import Rubik.OddHTMKernelDepthSixAHNHNAEntryCheck0
public import Rubik.OddHTMKernelDepthSixAHNHNAEntryCheck1
public import Rubik.OddHTMKernelDepthSixAHNHNAEntryCheck2
public import Rubik.OddHTMKernelDepthSixAHNHNAEntryCheck3
public import Rubik.OddHTMKernelDepthSixAHNHNAEntryCheck4
public import Rubik.OddHTMKernelDepthSixAHNHNAEntryCheck5
public import Rubik.OddHTMKernelDepthSixAHNHNAEntryCheck6
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

private theorem ahnhnaEntryPage_checked (b : Fin 27) : checkAHNHNAEntryPage b = true := by
  fin_cases b
  · exact ahnhnaEntryPage0_checked
  · exact ahnhnaEntryPage1_checked
  · exact ahnhnaEntryPage2_checked
  · exact ahnhnaEntryPage3_checked
  · exact ahnhnaEntryPage4_checked
  · exact ahnhnaEntryPage5_checked
  · exact ahnhnaEntryPage6_checked
  · exact ahnhnaEntryPage7_checked
  · exact ahnhnaEntryPage8_checked
  · exact ahnhnaEntryPage9_checked
  · exact ahnhnaEntryPage10_checked
  · exact ahnhnaEntryPage11_checked
  · exact ahnhnaEntryPage12_checked
  · exact ahnhnaEntryPage13_checked
  · exact ahnhnaEntryPage14_checked
  · exact ahnhnaEntryPage15_checked
  · exact ahnhnaEntryPage16_checked
  · exact ahnhnaEntryPage17_checked
  · exact ahnhnaEntryPage18_checked
  · exact ahnhnaEntryPage19_checked
  · exact ahnhnaEntryPage20_checked
  · exact ahnhnaEntryPage21_checked
  · exact ahnhnaEntryPage22_checked
  · exact ahnhnaEntryPage23_checked
  · exact ahnhnaEntryPage24_checked
  · exact ahnhnaEntryPage25_checked
  · exact ahnhnaEntryPage26_checked

theorem depthSixAHNHNAEntryGeometry_checked (j : Fin 864) :
    (depthSixAHNHNAEntryGeometry j).check depthSixAHNHNAOriginalBase 6 9 = true := by
  let b : Fin 27 := ⟨j.val / 32, by have := j.isLt; omega⟩
  let i : Fin 32 := ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩
  have eq : depthSixAHNHNAEntrySlot b i = j := Fin.ext (Nat.div_add_mod _ _)
  have checked := List.all_eq_true.mp (ahnhnaEntryPage_checked b) i (List.mem_finRange i)
  rwa [eq] at checked

def depthSixAHNHNAEntry (j : Fin 864) : CosetEntryWord := (depthSixAHNHNAEntryGeometry j).entry

def depthSixAHNHNAEntryCorners (j : Fin 864) : Vector (Fin 8) 8 := (depthSixAHNHNAEntryGeometry j).cornerImage

def depthSixAHNHNAEntryMiddle (j : Fin 864) : Fin 24 → Fin 24 := (depthSixAHNHNAEntryGeometry j).middlePull

def depthSixAHNHNAEntryRoute (j : Fin 864) : RawColumnRoute := (depthSixAHNHNAEntryGeometry j).edgeRoute

def depthSixAHNHNARadius (j : Fin 864) : Nat := 20 - (depthSixAHNHNAEntry j).moves.length

theorem depthSixAHNHNAEntry_fit (j : Fin 864) :
    (depthSixAHNHNAEntry j).moves.length + depthSixAHNHNARadius j ≤ 20 := by
  have bounds := CosetEntryGeometry.length_bounds (depthSixAHNHNAEntryGeometry_checked j)
  change 6 ≤ (depthSixAHNHNAEntry j).moves.length ∧ (depthSixAHNHNAEntry j).moves.length ≤ 9 at bounds
  unfold depthSixAHNHNARadius
  omega

theorem depthSixAHNHNARadius_cases (j : Fin 864) :
    depthSixAHNHNARadius j = 11 ∨ depthSixAHNHNARadius j = 12 ∨
      depthSixAHNHNARadius j = 13 ∨ depthSixAHNHNARadius j = 14 := by
  have bounds := CosetEntryGeometry.length_bounds (depthSixAHNHNAEntryGeometry_checked j)
  change 6 ≤ (depthSixAHNHNAEntry j).moves.length ∧ (depthSixAHNHNAEntry j).moves.length ≤ 9 at bounds
  unfold depthSixAHNHNARadius
  omega

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
