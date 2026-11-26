module

public import Rubik.OddHTMKernelDepthFiveADMHPColumnShifts
public import Rubik.OddHTMKernelDepthFiveADMHPRepairData
public import Rubik.OddHTMKernelCosetColumnRadii
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

abbrev ADMHPColumnBlock := Vector (List (CosetColumnSource 27)) 64

def admhpBlockCorner (b : Fin 630) (j : Fin 64) : Fin 40320 :=
  ⟨64 * b.val + j.val, by have := b.isLt; have := j.isLt; omega⟩

def checkADMHPColumnBlock (prior : CosetColumnRows 27) (b : Fin 630) (block : ADMHPColumnBlock) : Bool :=
  (List.finRange 64).all fun j =>
    let c := admhpBlockCorner b j
    checkCosetColumnsAt depthFiveADMHPCornerImage depthFiveADMHPColumnShift prior
      c (depthFiveADMHPHoles c) block[j.val]

theorem depthFiveADMHP_solved_of_column_blocks {prior : CosetColumnRows 27}
    (rows : ∀ j c, RawColumnSound (depthFiveADMHPRadius j) c (prior j c))
    (blocks : Fin 630 → ADMHPColumnBlock)
    (checked : ∀ b, checkADMHPColumnBlock prior b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFiveADMHPBase)) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFiveADMHPBase _ reachable phase
  intro c
  let b : Fin 630 := ⟨c.val / 64, by have := c.isLt; omega⟩
  let j : Fin 64 := ⟨c.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : admhpBlockCorner b j = c := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  exact checkCosetColumnsAt_sound depthFiveADMHPEntry_checked depthFiveADMHPEntry_fit
    depthFiveADMHPCornerImage_correct depthFiveADMHPColumnShift_valid rows
    (depthFiveADMHPHoles_sound _) (List.all_eq_true.mp (checked b) j (List.mem_finRange j))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
