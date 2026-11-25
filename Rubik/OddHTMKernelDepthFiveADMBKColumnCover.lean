module

public import Rubik.OddHTMKernelDepthFiveADMBKColumnShifts
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

abbrev ADMBKColumnBlock := Vector (List (CosetColumnSource 30)) 64

def admbkBlockCorner (b : Fin 630) (j : Fin 64) : Fin 40320 :=
  ⟨64 * b.val + j.val, by have := b.isLt; have := j.isLt; omega⟩

def checkADMBKColumnBlock (prior : Fin 40320 → Nat) (b : Fin 630) (block : ADMBKColumnBlock) : Bool :=
  (List.finRange 64).all fun j =>
    checkCosetColumnsRecorded depthFiveADMBKCornerImage depthFiveADMBKColumnShift prior
      (admbkBlockCorner b j) [] block[j.val]

theorem depthFiveADMBK_solved_of_column_blocks {prior : Fin 40320 → Nat}
    (rows : ∀ c, RawColumnSound 15 c (prior c)) (blocks : Fin 630 → ADMBKColumnBlock)
    (checked : ∀ b, checkADMBKColumnBlock prior b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFiveADMBKBase)) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFiveADMBKBase _ reachable phase
  intro c
  let b : Fin 630 := ⟨c.val / 64, by have := c.isLt; omega⟩
  let j : Fin 64 := ⟨c.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : admbkBlockCorner b j = c := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  apply checkCosetColumns_sound (holes := []) depthFiveADMBKEntry_checked
    (fun entry => (depthFiveADMBKEntry_length entry).symm ▸ (by decide : 5 + 15 ≤ 20))
    depthFiveADMBKColumnShift_valid rows
  · intro p _ marked
    simp [rawColumnHoleBits, rowBits] at marked
  · have check := List.all_eq_true.mp (checked b) j (List.mem_finRange j)
    exact checkCosetColumns_of_recorded depthFiveADMBKCornerImage_correct check

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
