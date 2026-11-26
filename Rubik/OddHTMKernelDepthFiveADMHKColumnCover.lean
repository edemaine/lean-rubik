module

public import Rubik.OddHTMKernelDepthFiveADMHKColumnShifts
public import Rubik.OddHTMKernelDepthFiveADMHKRepairData
public import Rubik.OddHTMKernelCosetColumnRadii
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

abbrev ADMHKColumnBlock := Vector (List (CosetColumnSource 56)) 64

def admhkBlockCorner (b : Fin 630) (j : Fin 64) : Fin 40320 :=
  ⟨64 * b.val + j.val, by have := b.isLt; have := j.isLt; omega⟩

def checkADMHKColumnBlock (prior : CosetColumnRows 56) (b : Fin 630) (block : ADMHKColumnBlock) : Bool :=
  (List.finRange 64).all fun j =>
    let c := admhkBlockCorner b j
    checkCosetColumnsAt depthFiveADMHKCornerImage depthFiveADMHKColumnShift prior
      c (depthFiveADMHKHoles c) block[j.val]

theorem depthFiveADMHK_solved_of_column_blocks {prior : CosetColumnRows 56}
    (rows : ∀ j c, RawColumnSound (depthFiveADMHKRadius j) c (prior j c))
    (blocks : Fin 630 → ADMHKColumnBlock)
    (checked : ∀ b, checkADMHKColumnBlock prior b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFiveADMHKBase)) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFiveADMHKBase _ reachable phase
  intro c
  let b : Fin 630 := ⟨c.val / 64, by have := c.isLt; omega⟩
  let j : Fin 64 := ⟨c.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : admhkBlockCorner b j = c := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  exact checkCosetColumnsAt_sound depthFiveADMHKEntry_checked depthFiveADMHKEntry_fit
    depthFiveADMHKCornerImage_correct depthFiveADMHKColumnShift_valid rows
    (depthFiveADMHKHoles_sound _) (List.all_eq_true.mp (checked b) j (List.mem_finRange j))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
