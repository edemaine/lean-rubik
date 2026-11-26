module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
public import Rubik.OddHTMKernelPhaseLabelPlanes

/-! Check the saved repairs using packed replay and parallel sticker labels. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def checkFastAHNHNARepairAt (page : Fin 630) (slot : Fin 64) : Bool :=
  let corner := depthSixAHNHNARepairPageCorner page slot
  let records := depthSixAHNHNARepairWordsAt page slot
  (records.map (decodeAHNHNARepair corner)).all (CosetSolutionWord.checkBitPlanes depthSixAHNHNAUndo 20)

def checkFastAHNHNARepairSlice (page : Fin 630) (start count : Nat) : Bool :=
  (List.range count).all fun i => checkFastAHNHNARepairAt page (Fin.ofNat 64 (start + i))

theorem checkFastAHNHNARepairSlice_eq (page : Fin 630) (start count : Nat) :
    checkFastAHNHNARepairSlice page start count = checkDepthSixAHNHNARepairSlice page start count := by
  simp only [checkFastAHNHNARepairSlice, checkFastAHNHNARepairAt, checkDepthSixAHNHNARepairSlice,
    checkDepthSixAHNHNARepairAt, checkAHNHNARepairRow, CosetSolutionWord.checkBitPlanes_eq]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
