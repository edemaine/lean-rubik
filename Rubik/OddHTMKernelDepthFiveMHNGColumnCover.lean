module

public import Rubik.OddHTMKernelDepthFiveMHNGColumnShifts
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairData
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairData
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

abbrev MHNGColumnBlock := Vector (List (CosetColumnSource 46)) 64

def mhngBlockCorner (b : Fin 630) (j : Fin 64) : Fin 40320 :=
  ⟨64 * b.val + j.val, by have := b.isLt; have := j.isLt; omega⟩

def depthFiveMHNGHoles (i : Fin 3) (c : Fin 40320) : List (Fin 40320) :=
  (#v[depthFiveMHNGMHoles, depthFiveMHNGNHoles, depthFiveMHNGQHoles])[i.val] c

theorem depthFiveMHNGHoles_sound (i : Fin 3) (c : Fin 40320) :
    CosetRowSound (depthFourPosition (depthFiveMHNGBase i)) 20 c (rawColumnHoleBits c (depthFiveMHNGHoles i c)) := by
  fin_cases i
  · exact depthFiveMHNGMHoles_sound c
  · exact depthFiveMHNGNHoles_sound c
  · exact depthFiveMHNGQHoles_sound c

def checkMHNGColumnBlock (prior : CosetColumnRows 46) (b : Fin 630) (block : MHNGColumnBlock) : Bool :=
  (List.finRange 64).all fun j =>
    let c := mhngBlockCorner b j
    checkCosetColumnsAt depthFiveMHNGCornerImage depthFiveMHNGColumnShift prior
      c (depthFiveMHNGHoles 0 c) block[j.val] &&
    (List.finRange 3).all fun i => decide (depthFiveMHNGHoles i c = depthFiveMHNGHoles 0 c)

theorem depthFiveMHNG_solved_of_column_blocks (i : Fin 3) {prior : CosetColumnRows 46}
    (proved : ∀ j c, RawColumnSound (depthFiveMHNGRadius j) c (prior j c))
    (blocks : Fin 630 → MHNGColumnBlock)
    (checked : ∀ b, checkMHNGColumnBlock prior b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition (depthFiveMHNGBase i))) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows (depthFiveMHNGBase i) _ reachable phase
  intro c
  let b : Fin 630 := ⟨c.val / 64, by have := c.isLt; omega⟩
  let j : Fin 64 := ⟨c.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : mhngBlockCorner b j = c := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  have row := List.all_eq_true.mp (checked b) j (List.mem_finRange j)
  obtain ⟨coverage, same⟩ := Bool.and_eq_true_iff.mp row
  have holes : depthFiveMHNGHoles i (mhngBlockCorner b j) =
      depthFiveMHNGHoles 0 (mhngBlockCorner b j) :=
    of_decide_eq_true (List.all_eq_true.mp same i (List.mem_finRange i))
  have repairs := depthFiveMHNGHoles_sound i (mhngBlockCorner b j)
  rw [holes] at repairs
  exact checkCosetColumnsAt_sound (fun j => depthFiveMHNGEntry_checked j i)
    (fun j => depthFiveMHNGEntry_fit j i) (fun j => depthFiveMHNGCornerImage_correct j)
    depthFiveMHNGColumnShift_valid proved repairs coverage

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
