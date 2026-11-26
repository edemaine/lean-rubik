module

public import Rubik.OddHTMKernelCosetFastColumns
public import Rubik.OddHTMKernelDepthFourADMPColumnCover
import Mathlib.Tactic

/-! Reuse the checked ADMP corner images across the shared column cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFourADMPRecordedCorners (j : Fin 16) : Vector (Fin 8) 8 :=
  (#v[#v[0, 1, 2, 3, 4, 5, 6, 7],
    #v[5, 4, 2, 3, 1, 0, 6, 7],
    #v[0, 1, 7, 6, 4, 5, 3, 2],
    #v[5, 4, 7, 6, 1, 0, 3, 2],
    #v[3, 2, 1, 0, 4, 5, 6, 7],
    #v[5, 4, 1, 0, 2, 3, 6, 7],
    #v[3, 2, 7, 6, 4, 5, 0, 1],
    #v[5, 4, 7, 6, 2, 3, 0, 1],
    #v[0, 1, 2, 3, 7, 6, 5, 4],
    #v[6, 7, 2, 3, 1, 0, 5, 4],
    #v[0, 1, 4, 5, 7, 6, 3, 2],
    #v[6, 7, 4, 5, 1, 0, 3, 2],
    #v[3, 2, 1, 0, 7, 6, 5, 4],
    #v[6, 7, 1, 0, 2, 3, 5, 4],
    #v[3, 2, 4, 5, 7, 6, 0, 1],
    #v[6, 7, 4, 5, 2, 3, 0, 1]] : Vector (Vector (Fin 8) 8) 16)[j.val]

theorem depthFourADMPRecordedCorners_correct (j : Fin 16) (k : Fin 8) :
    (depthFourADMPRecordedCorners j)[k.val] = corners (routedPhaseWord (depthFourADMPEntry j).shift) k := by
  suffices checked : (List.finRange 8).all (fun a =>
      (depthFourADMPRecordedCorners j)[a.val] == corners (routedPhaseWord (depthFourADMPEntry j).shift) a) = true by
    exact beq_iff_eq.mp (List.all_eq_true.mp checked k (List.mem_finRange k))
  fin_cases j <;> decide +kernel

def checkDepthFourADMPColumnBlockFast (prior : Fin 40320 → Nat) (b : Fin 84)
    (block : DepthFourADMPColumnBlock) : Bool :=
  (List.finRange 64).all fun i =>
    let c := depthFourADMPBlockCorner b i
    checkFastCosetColumns depthFourADMPRecordedCorners depthFourADMPColumnShift prior c
      (depthFourADMPRowHoles c) block[i.val]

theorem checkDepthFourADMPColumnBlock_of_fast {prior : Fin 40320 → Nat} {b : Fin 84}
    {block : DepthFourADMPColumnBlock}
    (checked : checkDepthFourADMPColumnBlockFast prior b block = true) :
    checkDepthFourADMPColumnBlock prior b block = true := by
  exact List.all_eq_true.mpr fun i used =>
    checkCosetColumns_of_fast depthFourADMPColumnShift_valid depthFourADMPRecordedCorners_correct
      (List.all_eq_true.mp checked i used)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
