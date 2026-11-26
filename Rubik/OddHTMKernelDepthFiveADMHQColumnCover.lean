module

public import Rubik.OddHTMKernelDepthFiveADMHQColumnShifts
public import Rubik.OddHTMKernelDepthFiveADMHQRepairData
public import Rubik.OddHTMKernelCosetColumnRadii
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

abbrev ADMHQColumnBlock := Vector (List (CosetColumnSource 110)) 64

def admhqBlockCorner (b : Fin 630) (j : Fin 64) : Fin 40320 :=
  ⟨64 * b.val + j.val, by have := b.isLt; have := j.isLt; omega⟩

def checkADMHQColumnBlock (prior : CosetColumnRows 110) (b : Fin 630) (block : ADMHQColumnBlock) : Bool :=
  (List.finRange 64).all fun j =>
    let c := admhqBlockCorner b j
    checkCosetColumnsAt depthFiveADMHQCornerImage depthFiveADMHQColumnShift prior
      c (depthFiveADMHQHoles c) block[j.val]

theorem depthFiveADMHQ_solved_of_column_blocks {prior : CosetColumnRows 110}
    (rows : ∀ j c, RawColumnSound (depthFiveADMHQRadius j) c (prior j c))
    (blocks : Fin 630 → ADMHQColumnBlock)
    (checked : ∀ b, checkADMHQColumnBlock prior b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFiveADMHQBase)) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFiveADMHQBase _ reachable phase
  intro c
  let b : Fin 630 := ⟨c.val / 64, by have := c.isLt; omega⟩
  let j : Fin 64 := ⟨c.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : admhqBlockCorner b j = c := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  exact checkCosetColumnsAt_sound depthFiveADMHQEntry_checked depthFiveADMHQEntry_fit
    depthFiveADMHQCornerImage_correct depthFiveADMHQColumnShift_valid rows
    (depthFiveADMHQHoles_sound _) (List.all_eq_true.mp (checked b) j (List.mem_finRange j))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
