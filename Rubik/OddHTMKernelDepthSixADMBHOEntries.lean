module

public import Rubik.OddHTMKernelDepthSixADMBHOEntryCheck0
public import Rubik.OddHTMKernelDepthSixADMBHOEntryCheck1
public import Rubik.OddHTMKernelDepthSixADMBHOEntryCheck2
public import Rubik.OddHTMKernelDepthSixADMBHOEntryCheck3
public import Rubik.OddHTMKernelDepthSixADMBHOEntryCheck4
public import Rubik.OddHTMKernelDepthSixADMBHOEntryCheck5
public import Rubik.OddHTMKernelDepthSixADMBHOEntryCheck6
public import Rubik.OddHTMKernelDepthSixADMBHOEntryCheck7
public import Rubik.OddHTMKernelDepthSixADMBHOEntryCheck8
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem admbhoEntryPage_checked (p : Fin 33) : checkADMBHOEntryPage p = true := by
  fin_cases p
  · exact admbhoEntryPage0_checked
  · exact admbhoEntryPage1_checked
  · exact admbhoEntryPage2_checked
  · exact admbhoEntryPage3_checked
  · exact admbhoEntryPage4_checked
  · exact admbhoEntryPage5_checked
  · exact admbhoEntryPage6_checked
  · exact admbhoEntryPage7_checked
  · exact admbhoEntryPage8_checked
  · exact admbhoEntryPage9_checked
  · exact admbhoEntryPage10_checked
  · exact admbhoEntryPage11_checked
  · exact admbhoEntryPage12_checked
  · exact admbhoEntryPage13_checked
  · exact admbhoEntryPage14_checked
  · exact admbhoEntryPage15_checked
  · exact admbhoEntryPage16_checked
  · exact admbhoEntryPage17_checked
  · exact admbhoEntryPage18_checked
  · exact admbhoEntryPage19_checked
  · exact admbhoEntryPage20_checked
  · exact admbhoEntryPage21_checked
  · exact admbhoEntryPage22_checked
  · exact admbhoEntryPage23_checked
  · exact admbhoEntryPage24_checked
  · exact admbhoEntryPage25_checked
  · exact admbhoEntryPage26_checked
  · exact admbhoEntryPage27_checked
  · exact admbhoEntryPage28_checked
  · exact admbhoEntryPage29_checked
  · exact admbhoEntryPage30_checked
  · exact admbhoEntryPage31_checked
  · exact admbhoEntryPage32_checked

theorem depthSixADMBHOEntryGeometry_checked (j : Fin 1039) :
    (depthSixADMBHOEntryGeometry j).check depthSixADMBHOBase 6 7 = true := by
  let p : Fin 33 := ⟨j.val / 32, by have := j.isLt; omega⟩
  let s : Fin 32 := ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩
  have eq : depthSixADMBHOEntrySlot p s = j := Fin.ext (by
    change (32 * (j.val / 32) + j.val % 32) % 1039 = j.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt j.isLt])
  have checked := List.all_eq_true.mp (admbhoEntryPage_checked p) s (List.mem_finRange s)
  rwa [eq] at checked

def depthSixADMBHOEntry (j : Fin 1039) : CosetEntryWord :=
  (depthSixADMBHOEntryGeometry j).entry

def depthSixADMBHOCorners (j : Fin 1039) : Vector (Fin 8) 8 :=
  (depthSixADMBHOEntryGeometry j).cornerImage

def depthSixADMBHORoute (j : Fin 1039) : RawColumnRoute :=
  (depthSixADMBHOEntryGeometry j).edgeRoute

def depthSixADMBHOMiddle (j : Fin 1039) : Fin 24 → Fin 24 :=
  (depthSixADMBHOEntryGeometry j).middlePull

def depthSixADMBHORadius (j : Fin 1039) : Nat := 20 - (depthSixADMBHOEntry j).moves.length

theorem depthSixADMBHOEntry_fit (j : Fin 1039) :
    (depthSixADMBHOEntry j).moves.length + depthSixADMBHORadius j ≤ 20 := by
  have length := CosetEntryGeometry.length_bounds (depthSixADMBHOEntryGeometry_checked j)
  change 6 ≤ (depthSixADMBHOEntry j).moves.length ∧ (depthSixADMBHOEntry j).moves.length ≤ 7 at length
  unfold depthSixADMBHORadius
  omega

theorem depthSixADMBHORadius_cases (j : Fin 1039) :
    depthSixADMBHORadius j = 13 ∨ depthSixADMBHORadius j = 14 := by
  have length := CosetEntryGeometry.length_bounds (depthSixADMBHOEntryGeometry_checked j)
  change 6 ≤ (depthSixADMBHOEntry j).moves.length ∧ (depthSixADMBHOEntry j).moves.length ≤ 7 at length
  unfold depthSixADMBHORadius
  omega

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
