module

public import Rubik.OddHTMKernelDepthFiveMHBNGColumnShifts
public import Rubik.OddHTMKernelDepthFiveMHBNGRepairData
public import Rubik.OddHTMKernelCosetColumnRadii
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

abbrev MHBNGColumnBlock := Vector (List (CosetColumnSource 42)) 64

def mhbngBlockCorner (b : Fin 630) (j : Fin 64) : Fin 40320 :=
  ⟨64 * b.val + j.val, by have := b.isLt; have := j.isLt; omega⟩

def checkMHBNGColumnBlock (prior : CosetColumnRows 42) (b : Fin 630) (block : MHBNGColumnBlock) : Bool :=
  (List.finRange 64).all fun j =>
    let c := mhbngBlockCorner b j
    checkCosetColumnsAt depthFiveMHBNGCornerImage depthFiveMHBNGColumnShift prior
      c (depthFiveMHBNGHoles c) block[j.val]

theorem depthFiveMHBNG_solved_of_column_blocks {prior : CosetColumnRows 42}
    (rows : ∀ j c, RawColumnSound (depthFiveMHBNGRadius j) c (prior j c))
    (blocks : Fin 630 → MHBNGColumnBlock)
    (checked : ∀ b, checkMHBNGColumnBlock prior b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFiveMHBNGBase)) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFiveMHBNGBase _ reachable phase
  intro c
  let b : Fin 630 := ⟨c.val / 64, by have := c.isLt; omega⟩
  let j : Fin 64 := ⟨c.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : mhbngBlockCorner b j = c := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  exact checkCosetColumnsAt_sound depthFiveMHBNGEntry_checked depthFiveMHBNGEntry_fit
    depthFiveMHBNGCornerImage_correct depthFiveMHBNGColumnShift_valid rows
    (depthFiveMHBNGHoles_sound _) (List.all_eq_true.mp (checked b) j (List.mem_finRange j))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
