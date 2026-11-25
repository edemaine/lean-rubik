module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords11_112 : List CosetSolutionWord := [
  ⟨(35432, 12912, 0), 11, 0x48b0a1a1410f0⟩,
  ⟨(35432, 12912, 2), 11, 0x4866a60440550⟩,
  ⟨(35432, 12912, 3), 11, 0x4866a08d48550⟩,
  ⟨(35432, 12912, 5), 11, 0x48b0a48d48550⟩,
  ⟨(35432, 12913, 0), 11, 0x21a43b50d490ed⟩,
  ⟨(35432, 12913, 2), 11, 0x249039104410ed⟩,
  ⟨(35432, 12913, 3), 11, 0x2490391304854d⟩,
  ⟨(35432, 12913, 7), 11, 0x21a4541214054d⟩,
  ⟨(35432, 12913, 9), 11, 0x21a43b524410ed⟩,
  ⟨(35438, 7605, 3), 11, 0x1da15b5044402a⟩,
  ⟨(35438, 13527, 9), 11, 0x50d221300982b⟩,
  ⟨(35438, 13527, 11), 11, 0x4ca6914482c2b⟩,
  ⟨(35443, 37956, 0), 11, 0x3488685248202d⟩,
  ⟨(35477, 37223, 4), 11, 0x12076a5a68182d⟩,
  ⟨(35477, 37223, 6), 11, 0x120a8208b8182d⟩,
  ⟨(35477, 37223, 8), 11, 0x120a8260b0ac2d⟩,
  ⟨(35494, 32303, 0), 11, 0x6072208b09830⟩,
  ⟨(35496, 2956, 0), 11, 0x110d22209811a4⟩,
  ⟨(35496, 2956, 7), 11, 0x110d22428811a4⟩,
  ⟨(35496, 26005, 0), 11, 0x10cb0a0896a5a1⟩,
  ⟨(35496, 26005, 1), 10, 0x8a824896a5a1⟩,
  ⟨(35496, 26005, 2), 11, 0x115032a09221a1⟩,
  ⟨(35496, 26005, 3), 11, 0x115032a086a5a1⟩,
  ⟨(35496, 26005, 4), 11, 0x110922028221a1⟩,
  ⟨(35496, 26005, 5), 11, 0x10ed484eb6a5a1⟩,
  ⟨(35496, 26005, 6), 11, 0x1da721a086a5a1⟩,
  ⟨(35496, 26005, 7), 11, 0x115043521329a1⟩,
  ⟨(35496, 26005, 8), 10, 0x876a2086a5a1⟩,
  ⟨(35496, 26005, 9), 10, 0x876a209221a1⟩,
  ⟨(35496, 26005, 10), 11, 0x10ed3ac896a5a1⟩,
  ⟨(35496, 26005, 11), 10, 0x876a428221a1⟩
]

private theorem aPrefixWords11_112_checked : aPrefixWords11_112.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_112_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_112 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_112_checked c

def aPrefixWords11_113 : List CosetSolutionWord := [
  ⟨(35522, 3593, 0), 11, 0x248d385b0099ab⟩,
  ⟨(35522, 3593, 3), 11, 0x242d090ed819ab⟩,
  ⟨(35522, 3593, 4), 11, 0x18243c08d82026⟩,
  ⟨(35522, 3593, 6), 11, 0x19b050490225ab⟩,
  ⟨(35522, 3593, 11), 11, 0x2da1234e16a1ab⟩,
  ⟨(35522, 7774, 0), 10, 0x1b04356441201⟩,
  ⟨(35522, 7774, 1), 11, 0x36086a14d49201⟩,
  ⟨(35522, 7774, 2), 11, 0x360921d2d49201⟩,
  ⟨(35522, 7774, 4), 11, 0x36075856d49201⟩,
  ⟨(35522, 7774, 5), 11, 0x3607584c441201⟩,
  ⟨(35522, 7774, 6), 11, 0x3606540cd49201⟩,
  ⟨(35522, 7774, 9), 11, 0x360922e0759201⟩,
  ⟨(35522, 31197, 0), 11, 0x21a1310cb80489⟩,
  ⟨(35522, 31197, 1), 10, 0x1246ac870b608⟩,
  ⟨(35522, 31197, 2), 11, 0x19502182a0b608⟩,
  ⟨(35522, 31197, 3), 11, 0x21a133601425a9⟩,
  ⟨(35522, 31197, 4), 11, 0x21a1311446c0ca⟩,
  ⟨(35522, 31197, 6), 11, 0x18876850d81c86⟩,
  ⟨(35522, 31197, 7), 10, 0x10d098870b608⟩,
  ⟨(35522, 31197, 8), 11, 0x248d3048d42488⟩,
  ⟨(35522, 31197, 9), 11, 0x188a8112122a0b⟩,
  ⟨(35522, 31197, 10), 10, 0x1246982469da9⟩
]

private theorem aPrefixWords11_113_checked : aPrefixWords11_113.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_113_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_113 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_113_checked c

def aPrefixWords11_114 : List CosetSolutionWord := [
  ⟨(35538, 7604, 1), 11, 0x248d5854d81124⟩,
  ⟨(35538, 7604, 2), 11, 0x188a81161240c4⟩,
  ⟨(35538, 7604, 4), 11, 0x21a15c0e124104⟩,
  ⟨(35538, 7604, 5), 11, 0x248d3354124104⟩,
  ⟨(35538, 7604, 6), 11, 0x2da70c16d80564⟩,
  ⟨(35538, 7604, 7), 11, 0x21a13054d81124⟩,
  ⟨(35538, 7604, 9), 11, 0x2daa234c1240c4⟩,
  ⟨(35538, 7604, 10), 11, 0x188a810cd80564⟩,
  ⟨(35538, 25553, 6), 11, 0x2c2469e088248d⟩,
  ⟨(35538, 25553, 7), 11, 0x182a236080a08d⟩,
  ⟨(35538, 25553, 10), 11, 0x18270b6098248d⟩,
  ⟨(35571, 18546, 0), 11, 0x4c169da43ac89⟩,
  ⟨(35571, 18546, 1), 10, 0x2b6914482608⟩,
  ⟨(35571, 18546, 3), 11, 0x4c169da4484eb⟩,
  ⟨(35571, 18546, 6), 10, 0x260b4ed22208⟩,
  ⟨(35571, 18546, 7), 11, 0x56d2212d22489⟩,
  ⟨(35571, 18546, 8), 10, 0x2b6914482089⟩,
  ⟨(35571, 18546, 10), 11, 0x4c48212482089⟩,
  ⟨(35571, 18546, 11), 10, 0x260b5500a489⟩,
  ⟨(35571, 18548, 1), 11, 0x348b8114122489⟩,
  ⟨(35571, 18548, 2), 11, 0x34886c0e16ae08⟩,
  ⟨(35571, 18548, 3), 11, 0x348b810e122208⟩,
  ⟨(35571, 18548, 4), 11, 0x34860c14d82608⟩,
  ⟨(35571, 18548, 8), 11, 0x34860c14d82089⟩,
  ⟨(35571, 18548, 10), 11, 0x3489091500ac89⟩,
  ⟨(35648, 15307, 7), 11, 0x11016c1616c030⟩,
  ⟨(35710, 4823, 0), 11, 0x5a13048d0ae09⟩,
  ⟨(35710, 4823, 5), 11, 0x5a15b60181a09⟩
]

private theorem aPrefixWords11_114_checked : aPrefixWords11_114.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_114_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_114 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_114_checked c

def aPrefixWords11_115 : List CosetSolutionWord := [
  ⟨(35731, 3117, 0), 11, 0x1c9021a0b0ada4⟩,
  ⟨(35731, 3117, 4), 11, 0x19a44349051130⟩,
  ⟨(35731, 3117, 5), 11, 0x29a122dab82c2d⟩,
  ⟨(35731, 3117, 6), 11, 0x1e012182b2182d⟩,
  ⟨(35731, 3117, 7), 11, 0x1e0122e062182d⟩,
  ⟨(35731, 3117, 8), 11, 0x19a44920154110⟩,
  ⟨(35731, 3117, 9), 11, 0x2c2d405a43c110⟩,
  ⟨(35731, 3117, 10), 11, 0x1c9022c8b819a4⟩,
  ⟨(35731, 15070, 1), 11, 0x288d22c8b819a4⟩,
  ⟨(35731, 15070, 4), 11, 0x1c30099a6819a4⟩,
  ⟨(35731, 15070, 5), 11, 0x29ab2182b0b424⟩,
  ⟨(35731, 15070, 6), 11, 0x1e0669a060b424⟩,
  ⟨(35731, 15070, 7), 11, 0x288d22c860ada4⟩,
  ⟨(35731, 15070, 11), 11, 0x288d21a0b0ada4⟩,
  ⟨(35731, 26638, 4), 11, 0x48782da609830⟩,
  ⟨(35731, 26638, 5), 11, 0x4878188b09830⟩,
  ⟨(35731, 26638, 6), 11, 0x48a6ae0b6ac30⟩,
  ⟨(35731, 26638, 11), 11, 0x487818866ac30⟩,
  ⟨(35830, 3165, 4), 11, 0x120a699a822601⟩,
  ⟨(35882, 15551, 0), 11, 0x22076ada1804d0⟩,
  ⟨(35882, 15551, 5), 11, 0x242722c8d0b570⟩,
  ⟨(35882, 15551, 6), 11, 0x22076988d0b570⟩,
  ⟨(35882, 15551, 8), 11, 0x242a099a1804d0⟩,
  ⟨(35909, 8860, 3), 11, 0x1c2b6aa016a209⟩,
  ⟨(35909, 8860, 10), 11, 0x1c262282d22028⟩,
  ⟨(35909, 8860, 11), 11, 0x288b81e016a209⟩,
  ⟨(35984, 25917, 1), 11, 0x29a68182482430⟩,
  ⟨(35984, 25917, 6), 11, 0x1e0b099b00a030⟩,
  ⟨(35984, 25917, 7), 11, 0x1e066adb00a030⟩
]

private theorem aPrefixWords11_115_checked : aPrefixWords11_115.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_115_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_115 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_115_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
