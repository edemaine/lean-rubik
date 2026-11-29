module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairChecked
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle0
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle1
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle2
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle3
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle4
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle5
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle6
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle7
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle8
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle9
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle10
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle11
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle12
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle13
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle14
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle15
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle16
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle17
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle18
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle19
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle20
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle21
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle22
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle23
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle24
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle25
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle26
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle27
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle28
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle29
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle30
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle31
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle32
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle33
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle34
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle35
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle36
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle37
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle38
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle39
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle40
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle41
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle42
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle43
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle44
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle45
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle46
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle47
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle48
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle49
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle50
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle51
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle52
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle53
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle54
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle55
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle56
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle57
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle58
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle59
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle60
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle61
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnBundle62
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundles : Vector (Vector AHNHNAColumnBlock 40) 63 := ⟨#[
  ahnhnaColumnBundle0, ahnhnaColumnBundle1, ahnhnaColumnBundle2, ahnhnaColumnBundle3,
  ahnhnaColumnBundle4, ahnhnaColumnBundle5, ahnhnaColumnBundle6, ahnhnaColumnBundle7,
  ahnhnaColumnBundle8, ahnhnaColumnBundle9, ahnhnaColumnBundle10, ahnhnaColumnBundle11,
  ahnhnaColumnBundle12, ahnhnaColumnBundle13, ahnhnaColumnBundle14, ahnhnaColumnBundle15,
  ahnhnaColumnBundle16, ahnhnaColumnBundle17, ahnhnaColumnBundle18, ahnhnaColumnBundle19,
  ahnhnaColumnBundle20, ahnhnaColumnBundle21, ahnhnaColumnBundle22, ahnhnaColumnBundle23,
  ahnhnaColumnBundle24, ahnhnaColumnBundle25, ahnhnaColumnBundle26, ahnhnaColumnBundle27,
  ahnhnaColumnBundle28, ahnhnaColumnBundle29, ahnhnaColumnBundle30, ahnhnaColumnBundle31,
  ahnhnaColumnBundle32, ahnhnaColumnBundle33, ahnhnaColumnBundle34, ahnhnaColumnBundle35,
  ahnhnaColumnBundle36, ahnhnaColumnBundle37, ahnhnaColumnBundle38, ahnhnaColumnBundle39,
  ahnhnaColumnBundle40, ahnhnaColumnBundle41, ahnhnaColumnBundle42, ahnhnaColumnBundle43,
  ahnhnaColumnBundle44, ahnhnaColumnBundle45, ahnhnaColumnBundle46, ahnhnaColumnBundle47,
  ahnhnaColumnBundle48, ahnhnaColumnBundle49, ahnhnaColumnBundle50, ahnhnaColumnBundle51,
  ahnhnaColumnBundle52, ahnhnaColumnBundle53, ahnhnaColumnBundle54, ahnhnaColumnBundle55,
  ahnhnaColumnBundle56, ahnhnaColumnBundle57, ahnhnaColumnBundle58, ahnhnaColumnBundle59,
  ahnhnaColumnBundle60, ahnhnaColumnBundle61, ahnhnaColumnBundle62
], rfl⟩

private theorem ahnhnaColumnBundles_checked (b : Fin 63) (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (40 * b.val + i.val))
      ((ahnhnaColumnBundles.get b).get i) = true := by
  fin_cases b
  · exact ahnhnaColumnBundle0_checked i
  · exact ahnhnaColumnBundle1_checked i
  · exact ahnhnaColumnBundle2_checked i
  · exact ahnhnaColumnBundle3_checked i
  · exact ahnhnaColumnBundle4_checked i
  · exact ahnhnaColumnBundle5_checked i
  · exact ahnhnaColumnBundle6_checked i
  · exact ahnhnaColumnBundle7_checked i
  · exact ahnhnaColumnBundle8_checked i
  · exact ahnhnaColumnBundle9_checked i
  · exact ahnhnaColumnBundle10_checked i
  · exact ahnhnaColumnBundle11_checked i
  · exact ahnhnaColumnBundle12_checked i
  · exact ahnhnaColumnBundle13_checked i
  · exact ahnhnaColumnBundle14_checked i
  · exact ahnhnaColumnBundle15_checked i
  · exact ahnhnaColumnBundle16_checked i
  · exact ahnhnaColumnBundle17_checked i
  · exact ahnhnaColumnBundle18_checked i
  · exact ahnhnaColumnBundle19_checked i
  · exact ahnhnaColumnBundle20_checked i
  · exact ahnhnaColumnBundle21_checked i
  · exact ahnhnaColumnBundle22_checked i
  · exact ahnhnaColumnBundle23_checked i
  · exact ahnhnaColumnBundle24_checked i
  · exact ahnhnaColumnBundle25_checked i
  · exact ahnhnaColumnBundle26_checked i
  · exact ahnhnaColumnBundle27_checked i
  · exact ahnhnaColumnBundle28_checked i
  · exact ahnhnaColumnBundle29_checked i
  · exact ahnhnaColumnBundle30_checked i
  · exact ahnhnaColumnBundle31_checked i
  · exact ahnhnaColumnBundle32_checked i
  · exact ahnhnaColumnBundle33_checked i
  · exact ahnhnaColumnBundle34_checked i
  · exact ahnhnaColumnBundle35_checked i
  · exact ahnhnaColumnBundle36_checked i
  · exact ahnhnaColumnBundle37_checked i
  · exact ahnhnaColumnBundle38_checked i
  · exact ahnhnaColumnBundle39_checked i
  · exact ahnhnaColumnBundle40_checked i
  · exact ahnhnaColumnBundle41_checked i
  · exact ahnhnaColumnBundle42_checked i
  · exact ahnhnaColumnBundle43_checked i
  · exact ahnhnaColumnBundle44_checked i
  · exact ahnhnaColumnBundle45_checked i
  · exact ahnhnaColumnBundle46_checked i
  · exact ahnhnaColumnBundle47_checked i
  · exact ahnhnaColumnBundle48_checked i
  · exact ahnhnaColumnBundle49_checked i
  · exact ahnhnaColumnBundle50_checked i
  · exact ahnhnaColumnBundle51_checked i
  · exact ahnhnaColumnBundle52_checked i
  · exact ahnhnaColumnBundle53_checked i
  · exact ahnhnaColumnBundle54_checked i
  · exact ahnhnaColumnBundle55_checked i
  · exact ahnhnaColumnBundle56_checked i
  · exact ahnhnaColumnBundle57_checked i
  · exact ahnhnaColumnBundle58_checked i
  · exact ahnhnaColumnBundle59_checked i
  · exact ahnhnaColumnBundle60_checked i
  · exact ahnhnaColumnBundle61_checked i
  · exact ahnhnaColumnBundle62_checked i

def ahnhnaColumnBlocks (b : Fin 2520) : AHNHNAColumnBlock :=
  let group : Fin 63 := ⟨b.val / 40, by have := b.isLt; omega⟩
  let slot : Fin 40 := ⟨b.val % 40, Nat.mod_lt _ (by decide)⟩
  (ahnhnaColumnBundles.get group).get slot

theorem ahnhnaColumnBlocks_checked (b : Fin 2520) :
    checkAHNHNAColumnBlock b (ahnhnaColumnBlocks b) = true := by
  let group : Fin 63 := ⟨b.val / 40, by have := b.isLt; omega⟩
  let slot : Fin 40 := ⟨b.val % 40, Nat.mod_lt _ (by decide)⟩
  have eq : Fin.ofNat 2520 (40 * group.val + slot.val) = b := by
    apply Fin.ext
    change (40 * (b.val / 40) + b.val % 40) % 2520 = b.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt b.isLt]
  have verified := ahnhnaColumnBundles_checked group slot
  rwa [eq] at verified

theorem depthSixAHNHNA_solved {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne depthSixAHNHNAPosition) : SolvedBy 20 g := by
  exact depthSixAHNHNA_solved_of_column_blocks ahnhnaColumnBlocks
    depthSixAHNHNARepairs_checked ahnhnaColumnBlocks_checked reachable phase

theorem depthSixAHNHNAKey_twenty (w : List Turn) (key : validWordKey w = depthSixAHNHNAKey) :
    SolvedBy 20 (eval action w) :=
  depthSixAHNHNAKey_twenty_of_cover (fun _ reachable phase => depthSixAHNHNA_solved reachable phase) w key

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
