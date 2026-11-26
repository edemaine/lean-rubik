module

public import Rubik.OddHTMKernelDepthFiveMBKBMColumnShifts
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairData
public import Rubik.OddHTMKernelCosetColumnRadii
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

abbrev MBKBMColumnBlock := Vector (List (CosetColumnSource 36)) 64

def mbkbmBlockCorner (b : Fin 630) (j : Fin 64) : Fin 40320 :=
  ⟨64 * b.val + j.val, by have := b.isLt; have := j.isLt; omega⟩

def checkMBKBMColumnBlock (prior : CosetColumnRows 36) (b : Fin 630) (block : MBKBMColumnBlock) : Bool :=
  (List.finRange 64).all fun j =>
    let c := mbkbmBlockCorner b j
    checkCosetColumnsAt depthFiveMBKBMCornerImage depthFiveMBKBMColumnShift prior
      c (depthFiveMBKBMHoles c) block[j.val]

theorem depthFiveMBKBM_solved_of_column_blocks {prior : CosetColumnRows 36}
    (rows : ∀ j c, RawColumnSound (depthFiveMBKBMRadius j) c (prior j c))
    (blocks : Fin 630 → MBKBMColumnBlock)
    (checked : ∀ b, checkMBKBMColumnBlock prior b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFiveMBKBMBase)) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFiveMBKBMBase _ reachable phase
  intro c
  let b : Fin 630 := ⟨c.val / 64, by have := c.isLt; omega⟩
  let j : Fin 64 := ⟨c.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : mbkbmBlockCorner b j = c := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  exact checkCosetColumnsAt_sound depthFiveMBKBMEntry_checked depthFiveMBKBMEntry_fit
    depthFiveMBKBMCornerImage_correct depthFiveMBKBMColumnShift_valid rows
    (depthFiveMBKBMHoles_sound _) (List.all_eq_true.mp (checked b) j (List.mem_finRange j))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
