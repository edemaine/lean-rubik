module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords11_64 : List CosetSolutionWord := [
  ⟨(21939, 515, 2), 11, 0x202d4916123428⟩,
  ⟨(21969, 318, 2), 11, 0x202d4916123426⟩,
  ⟨(21970, 27127, 2), 11, 0x282a2410149101⟩,
  ⟨(21970, 27127, 4), 11, 0x1c872410149101⟩,
  ⟨(21970, 27127, 10), 11, 0x282a2410143521⟩,
  ⟨(21979, 25734, 0), 11, 0x2e01410e14b490⟩,
  ⟨(21979, 25734, 4), 11, 0x22070b5215b490⟩,
  ⟨(21979, 25734, 8), 11, 0x22070b51033490⟩,
  ⟨(21996, 27301, 4), 11, 0x1da8821a809c87⟩,
  ⟨(21996, 27301, 7), 11, 0x1da8821a80a82a⟩,
  ⟨(21996, 27301, 8), 11, 0x1da88248921c2a⟩,
  ⟨(21996, 27301, 9), 11, 0x1da90a08922887⟩,
  ⟨(21996, 27301, 10), 11, 0x1da90a60821c2a⟩,
  ⟨(21996, 27301, 11), 11, 0x1da88248922887⟩,
  ⟨(22033, 31232, 0), 10, 0x1704b56481da7⟩,
  ⟨(22033, 31232, 2), 11, 0x182922e01390cb⟩,
  ⟨(22033, 31232, 3), 10, 0xc1490c16a9a7⟩,
  ⟨(22033, 31232, 4), 10, 0x170404c482a0a⟩,
  ⟨(22033, 31232, 6), 10, 0xc14356482a0a⟩,
  ⟨(22033, 31232, 7), 11, 0x2e080a1416a9a7⟩,
  ⟨(22033, 31232, 8), 10, 0xc1490c169e0a⟩,
  ⟨(22033, 31232, 9), 10, 0x170404c481da7⟩,
  ⟨(22033, 31232, 10), 10, 0xc14356481da7⟩,
  ⟨(22033, 31232, 11), 10, 0x1704b56482a0a⟩,
  ⟨(22110, 30350, 1), 11, 0x2c280b4e168501⟩,
  ⟨(22110, 30350, 8), 11, 0x19a90b4e181101⟩,
  ⟨(22125, 36929, 3), 11, 0x2c2d8220141201⟩,
  ⟨(22145, 23460, 2), 10, 0x1046c10d229a8⟩,
  ⟨(22145, 23460, 4), 10, 0x1046c12481c29⟩,
  ⟨(22145, 23460, 10), 10, 0x1300910481c29⟩
]

private theorem aPrefixWords11_64_checked : aPrefixWords11_64.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_64_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_64 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_64_checked c

def aPrefixWords11_65 : List CosetSolutionWord := [
  ⟨(22158, 17125, 0), 11, 0x34304054d0a48b⟩,
  ⟨(22158, 17125, 4), 11, 0x34304054d0a1a6⟩,
  ⟨(22158, 17125, 9), 11, 0x34304b4e1825a6⟩,
  ⟨(22158, 17125, 11), 11, 0x34304b5446a08b⟩,
  ⟨(22205, 32286, 1), 11, 0x35014b42922824⟩,
  ⟨(22205, 32286, 2), 11, 0x352d4342922824⟩,
  ⟨(22205, 32286, 5), 11, 0x352d491a822824⟩,
  ⟨(22205, 32286, 11), 11, 0x35014060809c24⟩,
  ⟨(22216, 29821, 6), 11, 0x194d0a42b6c02d⟩,
  ⟨(22216, 29821, 10), 11, 0x22043ac2b6c02d⟩,
  ⟨(22249, 19950, 2), 11, 0x5a13117022da1⟩,
  ⟨(22249, 19950, 9), 11, 0x5a15b564699a1⟩,
  ⟨(22249, 19950, 11), 11, 0x5a15b4d022da1⟩,
  ⟨(22269, 703, 4), 11, 0x25a43ada6091a1⟩,
  ⟨(22354, 16297, 2), 11, 0x2a014c16d0988a⟩,
  ⟨(22354, 16297, 4), 11, 0x1da44b57021827⟩,
  ⟨(22354, 16297, 6), 11, 0x1da4405646ac8a⟩,
  ⟨(22424, 12616, 5), 11, 0x342a0a42982027⟩,
  ⟨(22424, 12616, 8), 11, 0x3427221a90a48a⟩,
  ⟨(22424, 38805, 3), 11, 0x354d5402822da8⟩,
  ⟨(22424, 38805, 4), 11, 0x34f05348809829⟩,
  ⟨(22424, 38805, 10), 11, 0x354d3b4896ac29⟩,
  ⟨(22424, 38805, 11), 11, 0x34f03c02822da8⟩,
  ⟨(22426, 11582, 5), 10, 0xeb2202b0a1a8⟩,
  ⟨(22435, 37083, 0), 11, 0x11a4492086c086⟩,
  ⟨(22435, 37083, 1), 11, 0x11a4492090920b⟩,
  ⟨(22443, 8777, 5), 11, 0x202a236060ada4⟩,
  ⟨(22443, 19516, 1), 11, 0x1a01404ed804cd⟩,
  ⟨(22443, 24025, 2), 11, 0x486684896ae01⟩,
  ⟨(22443, 24025, 10), 11, 0x4866848809a01⟩
]

private theorem aPrefixWords11_65_checked : aPrefixWords11_65.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_65_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_65 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_65_checked c

def aPrefixWords11_66 : List CosetSolutionWord := [
  ⟨(22473, 12344, 2), 11, 0x11646ae060b48d⟩,
  ⟨(22473, 36266, 0), 11, 0x114d3a42b69890⟩,
  ⟨(22473, 36266, 1), 11, 0x10cb22e0669890⟩,
  ⟨(22473, 36266, 2), 11, 0x114d3a42622c90⟩,
  ⟨(22473, 36266, 6), 11, 0x114d429ab22c90⟩,
  ⟨(22473, 36266, 8), 11, 0x114d590e969890⟩,
  ⟨(22473, 36266, 10), 11, 0x10cb2182622c90⟩,
  ⟨(22516, 39801, 11), 11, 0x5a15b60182c88⟩,
  ⟨(22521, 34066, 5), 11, 0x24260c144690c4⟩,
  ⟨(22521, 34066, 11), 11, 0x220b0c144804c4⟩,
  ⟨(22585, 22707, 7), 11, 0x56482024829a6⟩,
  ⟨(22585, 34910, 2), 11, 0x3488690cd391ab⟩,
  ⟨(22585, 34910, 5), 11, 0x34892416d391ab⟩,
  ⟨(22751, 20135, 11), 11, 0x28876a4298208d⟩,
  ⟨(22782, 28650, 9), 11, 0x2a07691215b4c1⟩,
  ⟨(22822, 20033, 0), 11, 0x36086a60921889⟩,
  ⟨(22822, 20033, 1), 11, 0x36092220921889⟩,
  ⟨(22822, 20033, 5), 11, 0x40e158530411a7⟩,
  ⟨(22822, 20033, 7), 11, 0x36092242982c89⟩,
  ⟨(22822, 20033, 8), 11, 0x40e158504491a7⟩,
  ⟨(22822, 20033, 9), 11, 0x40e1335214860a⟩,
  ⟨(22822, 20033, 11), 11, 0x36086a0880ae08⟩,
  ⟨(22822, 30346, 0), 10, 0x1a14848d0a206⟩,
  ⟨(22822, 30346, 8), 11, 0x3426536046a02b⟩,
  ⟨(22822, 30346, 11), 11, 0x116d0a48d0a82b⟩,
  ⟨(22825, 40301, 0), 11, 0x3430584ed09888⟩,
  ⟨(22825, 40301, 9), 11, 0x343033541819a9⟩,
  ⟨(22852, 911, 1), 11, 0x110d0ac270b609⟩,
  ⟨(22852, 911, 4), 11, 0x11246988a0b609⟩,
  ⟨(22852, 911, 10), 11, 0x110d0982482a08⟩,
  ⟨(22898, 28471, 0), 10, 0x2b684880a48d⟩
]

private theorem aPrefixWords11_66_checked : aPrefixWords11_66.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_66_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_66 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_66_checked c

def aPrefixWords11_67 : List CosetSolutionWord := [
  ⟨(22983, 2206, 4), 11, 0x4026820303910d⟩,
  ⟨(22983, 2206, 8), 11, 0x402b222043b52d⟩,
  ⟨(22983, 2206, 9), 11, 0x4026825a15352d⟩,
  ⟨(22994, 36768, 1), 11, 0x29a433521825a7⟩,
  ⟨(22994, 36768, 2), 11, 0x1e0159101825a7⟩,
  ⟨(22994, 36768, 4), 11, 0x29a4585046a60a⟩,
  ⟨(22994, 36768, 5), 11, 0x1e015912d0a1a7⟩,
  ⟨(22994, 36768, 6), 11, 0x1e01341246a60a⟩,
  ⟨(22994, 36768, 10), 11, 0x29a4585302220a⟩,
  ⟨(22994, 36768, 11), 11, 0x1e013410d0a1a7⟩
]

private theorem aPrefixWords11_67_checked : aPrefixWords11_67.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_67_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_67 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_67_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
