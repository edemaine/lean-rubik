module

public import Rubik.OddHTMKernelDepthSixMHKEBPSavedRow
public import Rubik.OddHTMKernelPhaseLabelPlanes

/-! Check MHKEBP repair words in independent batches with packed sticker labels. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def checkMHKEBPSavedWordsFast (corner : Fin 40320) (records : List Nat) : Bool :=
  (mhkebpSavedWords corner records).all (CosetSolutionWord.checkBitPlanes depthSixMHKEBPUndo 20)

theorem checkMHKEBPSavedWordsFast_eq (corner : Fin 40320) (records : List Nat) :
    checkMHKEBPSavedWordsFast corner records = checkMHKEBPSavedWords corner records := by
  simp only [checkMHKEBPSavedWordsFast, checkMHKEBPSavedWords, CosetSolutionWord.checkBitPlanes_eq]

theorem checkMHKEBPSavedWords_append (corner : Fin 40320) (first second : List Nat) :
    checkMHKEBPSavedWords corner (first ++ second) =
      (checkMHKEBPSavedWords corner first && checkMHKEBPSavedWords corner second) := by
  simp only [checkMHKEBPSavedWords, mhkebpSavedWords, List.map_append, List.all_append]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
