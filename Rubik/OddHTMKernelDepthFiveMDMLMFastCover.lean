module

public import Rubik.OddHTMKernelDepthFiveMDMLMColumnBlocks
public import Rubik.OddHTMKernelCosetFastColumns
import Mathlib.Tactic

/-! Apply the faster column checker to the eight MDMLM subgroup entries. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def mdmlmRecordedCorners (j : Fin 8) : Vector (Fin 8) 8 :=
  (#v[#v[0, 1, 2, 3, 4, 5, 6, 7], #v[0, 7, 2, 3, 5, 4, 6, 1], #v[0, 7, 2, 5, 4, 3, 6, 1], #v[0, 1, 2, 5, 3, 4, 6, 7], #v[3, 7, 6, 1, 5, 2, 0, 4], #v[3, 4, 6, 1, 2, 5, 0, 7], #v[3, 7, 0, 1, 5, 4, 6, 2], #v[3, 2, 0, 1, 4, 5, 6, 7]] : Vector (Vector (Fin 8) 8) 8)[j.val]

theorem mdmlmRecordedCorners_correct (j : Fin 8) (k : Fin 8) :
    (mdmlmRecordedCorners j)[k.val] = corners (routedPhaseWord (depthFiveMDMLMEntry j).shift) k := by
  suffices checked : (List.finRange 8).all (fun a =>
      (mdmlmRecordedCorners j)[a.val] == corners (routedPhaseWord (depthFiveMDMLMEntry j).shift) a) = true by
    exact beq_iff_eq.mp (List.all_eq_true.mp checked k (List.mem_finRange k))
  fin_cases j <;> decide +kernel

def checkMDMLMSourceBlockFast (prior : Fin 40320 → Nat) (index : Fin 630) (block : MDMLMSourceBlock) : Bool :=
  (List.finRange 64).all fun i =>
    let corner := mdmlmBlockCorner index i
    depthFiveMDMLMSeedMask.testBit corner.val ||
      checkFastCosetColumns mdmlmRecordedCorners mdmlmColumnShift prior corner (depthFiveMDMLMRowHoles corner)
        block[i.val]

theorem checkMDMLMSourceBlock_of_fast {prior : Fin 40320 → Nat} {index : Fin 630} {block : MDMLMSourceBlock}
    (checked : checkMDMLMSourceBlockFast prior index block = true) :
    checkMDMLMSourceBlock prior index block = true := by
  apply List.all_eq_true.mpr
  intro i used
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked i used) with seeded | replay
  · exact Or.inl seeded
  · exact Or.inr (checkCosetColumns_of_fast mdmlmColumnShift_valid mdmlmRecordedCorners_correct replay)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
