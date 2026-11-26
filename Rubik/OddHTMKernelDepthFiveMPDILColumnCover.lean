module

public import Rubik.OddHTMKernelDepthFiveMPDILColumnShifts
public import Rubik.OddHTMKernelDepthFiveMPDILRepairData
public import Rubik.OddHTMKernelCosetColumnRadii
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

abbrev MPDILColumnBlock := Vector (List (CosetColumnSource 52)) 64

def mpdilBlockCorner (b : Fin 630) (j : Fin 64) : Fin 40320 :=
  ⟨64 * b.val + j.val, by have := b.isLt; have := j.isLt; omega⟩

def checkMPDILColumnBlock (prior : CosetColumnRows 52) (b : Fin 630) (block : MPDILColumnBlock) : Bool :=
  (List.finRange 64).all fun j =>
    let c := mpdilBlockCorner b j
    checkCosetColumnsAt depthFiveMPDILCornerImage depthFiveMPDILColumnShift prior
      c (depthFiveMPDILHoles c) block[j.val]

theorem depthFiveMPDIL_solved_of_column_blocks {prior : CosetColumnRows 52}
    (rows : ∀ j c, RawColumnSound (depthFiveMPDILRadius j) c (prior j c))
    (blocks : Fin 630 → MPDILColumnBlock)
    (checked : ∀ b, checkMPDILColumnBlock prior b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFiveMPDILBase)) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFiveMPDILBase _ reachable phase
  intro c
  let b : Fin 630 := ⟨c.val / 64, by have := c.isLt; omega⟩
  let j : Fin 64 := ⟨c.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : mpdilBlockCorner b j = c := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  exact checkCosetColumnsAt_sound depthFiveMPDILEntry_checked depthFiveMPDILEntry_fit
    depthFiveMPDILCornerImage_correct depthFiveMPDILColumnShift_valid rows
    (depthFiveMPDILHoles_sound _) (List.all_eq_true.mp (checked b) j (List.mem_finRange j))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
