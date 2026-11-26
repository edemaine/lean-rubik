module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnShifts
public import Rubik.OddHTMKernelDepthFiveADPBQRepairData
public import Rubik.OddHTMKernelCosetColumnRadii
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

abbrev ADPBQColumnBlock := Vector (List (CosetColumnSource 121)) 64

def adpbqBlockCorner (b : Fin 630) (j : Fin 64) : Fin 40320 :=
  ⟨64 * b.val + j.val, by have := b.isLt; have := j.isLt; omega⟩

def checkADPBQColumnBlock (prior : CosetColumnRows 121) (b : Fin 630) (block : ADPBQColumnBlock) : Bool :=
  (List.finRange 64).all fun j =>
    let c := adpbqBlockCorner b j
    checkCosetColumnsAt depthFiveADPBQCornerImage depthFiveADPBQColumnShift prior
      c (depthFiveADPBQHoles c) block[j.val]

theorem depthFiveADPBQ_solved_of_column_blocks {prior : CosetColumnRows 121}
    (rows : ∀ j c, RawColumnSound (depthFiveADPBQRadius j) c (prior j c))
    (blocks : Fin 630 → ADPBQColumnBlock)
    (checked : ∀ b, checkADPBQColumnBlock prior b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFiveADPBQBase)) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFiveADPBQBase _ reachable phase
  intro c
  let b : Fin 630 := ⟨c.val / 64, by have := c.isLt; omega⟩
  let j : Fin 64 := ⟨c.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : adpbqBlockCorner b j = c := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  exact checkCosetColumnsAt_sound depthFiveADPBQEntry_checked depthFiveADPBQEntry_fit
    depthFiveADPBQCornerImage_correct depthFiveADPBQColumnShift_valid rows
    (depthFiveADPBQHoles_sound _) (List.all_eq_true.mp (checked b) j (List.mem_finRange j))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
