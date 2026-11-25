module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords11_128 : List CosetSolutionWord := [
  ⟨(39930, 16392, 4), 11, 0x22044352122a04⟩,
  ⟨(39965, 22388, 7), 11, 0x2da16916d8120b⟩,
  ⟨(39993, 22569, 10), 11, 0x10d024144404d0⟩,
  ⟨(40002, 22515, 2), 11, 0x202a80501240c1⟩,
  ⟨(40002, 22515, 4), 11, 0x25a724121240c1⟩,
  ⟨(40002, 22515, 5), 11, 0x25aa0b50d80561⟩,
  ⟨(40002, 22515, 6), 11, 0x202a8052d80561⟩,
  ⟨(40139, 30505, 5), 11, 0x1e0622db022490⟩,
  ⟨(40139, 30505, 7), 11, 0x1e0b699b022490⟩,
  ⟨(40139, 30505, 10), 11, 0x29ab82c2482090⟩,
  ⟨(40233, 11170, 5), 11, 0x1c286912d81c89⟩,
  ⟨(40233, 11170, 7), 11, 0x1c292410d81c89⟩,
  ⟨(40233, 11170, 10), 11, 0x2888805645360b⟩,
  ⟨(40250, 5090, 5), 11, 0x2c8d3916d334e4⟩,
  ⟨(40250, 5090, 10), 11, 0x1a04534cd334e4⟩,
  ⟨(40250, 5090, 11), 11, 0x1a043c1645b4e4⟩,
  ⟨(40317, 3287, 5), 11, 0x188d8248924027⟩,
  ⟨(40317, 14861, 6), 11, 0x3607485045b430⟩,
  ⟨(40317, 14861, 10), 11, 0x360b219445b430⟩,
  ⟨(40317, 22708, 0), 11, 0x2c90435090b60b⟩,
  ⟨(40317, 22708, 7), 11, 0x214d2202a0b60b⟩
]

private theorem aPrefixWords11_128_checked : aPrefixWords11_128.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_128_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_128 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_128_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
