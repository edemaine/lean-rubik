module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns14Part57 : List SubgroupSolutionColumn := [
  ⟨⟨2159, 10331, #v[
    (14, 0x860a02b6a5aa0988b), (14, 0x860a0262188a8208b), (14, 0x860a02622daa2248b),
    (14, 0x860a026218876a5a6), (14, 0x860a02b6a5aa0ada6), (14, 0x860a02b6ac2a6a5a6),
    (14, 0x860a5a681a07221a6), (14, 0x860a02b6a0276ac8b), (14, 0x860a02622487819a6),
    (14, 0x860a026221aa0988b), (14, 0x860a0262248a6ac8b), (14, 0x8b8242b6a0276ac8b)
  ]⟩, 0xc3d70ad615d8⟩,
  ⟨⟨2159, 11106, #v[
    (14, 0x24824290c14d4b4c4), (14, 0x305849043544304c1), (14, 0x305849030550404c1),
    (14, 0x303360141150584c1), (14, 0x2482428810e4434c4), (14, 0x30336014115033561),
    (14, 0x2482208234ed4b4c4), (14, 0x30336014c0e4304c1), (14, 0x2482209810e4434c4),
    (14, 0x2482209810e449164), (14, 0x3033601585504b561), (14, 0x24822082355041164)
  ]⟩, 0x39fb02d615d8⟩,
  ⟨⟨2159, 12373, #v[
    (14, 0x206821a60a20a22209), (14, 0x206821ab8208782028), (14, 0x206824866a02a82028),
    (14, 0x20b220268208a6a609), (14, 0x20b225a60a20a22209), (14, 0x2068248b0a20a22209),
    (14, 0x206821ab81a0722e09), (14, 0x206821a60982a69a09), (14, 0x206821a60982782c28),
    (14, 0x206821ab81a0721828), (14, 0x206821a60a20a22428), (14, 0x20b2202b2188a82c28)
  ]⟩, 0x3ee0e2d615d8⟩,
  ⟨⟨2159, 12863, #v[
    (13, 0x48188b24150340c4), (14, 0x888050d4b4c140524), (14, 0x888050d4b57048524),
    (14, 0x888050d404d048524), (14, 0x890b530411614b504), (14, 0x88805244357048524),
    (13, 0x481886805415c0c4), (13, 0x4818868054130564), (13, 0x482dab690e15c0c4),
    (14, 0x8880524434c14b504), (13, 0x48188b240ed58564), (14, 0x888050d4b4c14b504)
  ]⟩, 0xd487e2d615d8⟩
]

private theorem depthFiveMHNGSubgroupColumns14Part57_checked :
    depthFiveMHNGSubgroupColumns14Part57.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns14Part57_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns14Part57 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns14Part57_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
