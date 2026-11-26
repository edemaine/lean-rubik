module

public import Rubik.OddHTMKernelDepthSixMHKEBPAxial
public import Rubik.OddHTMKernelPackedCosetRepairWord

/-! Check the saved solution words for six sampled positions of MHKEBP. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

def depthSixMHKEBPUndo : List (Fin 18) := [17, 1, 4, 10, 7, 14]

theorem depthSixMHKEBPUndo_correct :
    eval action (depthSixMHKEBPUndo.map turnAt) = depthSixMHKEBPPosition⁻¹ := by
  unfold depthSixMHKEBPPosition
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

def depthSixMHKEBPSampleRepairs : List CosetSolutionWord := [
  decodePackedCosetRepairWord 221 0xe1826f110c2530ca124082282d5b514,
  decodePackedCosetRepairWord 3269 0xd58710c48a820b10bcad4b6044c034,
  decodePackedCosetRepairWord 3269 0x33a70819cb011844440488214443614,
  decodePackedCosetRepairWord 3269 0x33a74819cb01184444001484cd4b614,
  decodePackedCosetRepairWord 6203 0x9f13454b40b0a4035c0644b50981834,
  decodePackedCosetRepairWord 7699 0xeaacf10ac8a79dc65118d82da749114
]

theorem depthSixMHKEBPSampleRepairs_checked :
    depthSixMHKEBPSampleRepairs.all (CosetSolutionWord.check depthSixMHKEBPUndo 20) = true := by
  decide +kernel

theorem depthSixMHKEBPSampleRepairs_sound (c : Fin 40320) :
    CosetRowSound depthSixMHKEBPPosition 20 c (CosetSolutionWord.rows depthSixMHKEBPSampleRepairs c) :=
  CosetSolutionWord.rows_sound depthSixMHKEBPUndo_correct depthSixMHKEBPSampleRepairs_checked c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
