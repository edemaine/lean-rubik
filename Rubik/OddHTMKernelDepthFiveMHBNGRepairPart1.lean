module

public import Rubik.OddHTMKernelDepthFiveMHBNGRepairModel
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMHBNGRepairs1 : List CosetSolutionColumn := [
  ⟨29568, 26124, #v[
    (20, 0x3408a62029098292416d404c4), (20, 0x3408a6202909829240c443564), (20, 0x599a13b02869a04384d030607),
    (20, 0x3408a625a80ae09690cd404c4), (20, 0x3408a6202881a080b4c1484c4), (20, 0x3408a625a809828690cd404c4),
    (20, 0x3408a6202881a09690cd4b564), (20, 0x3408a62029098292416d4b564), (20, 0x3408a6202882c890b4c1484c4),
    (20, 0x3408a6202881a09690cd404c4), (20, 0x3408a6202882c888056443564), (20, 0x3408a625a809829240c443564)
  ]⟩,
  ⟨35644, 20098, #v[
    (20, 0x440277988d5c0cd490cd404c4), (20, 0x440277988d304c4410cd4b564), (20, 0x440277988d3056d490cd404c4),
    (20, 0x440277988d5c1614056443564), (20, 0x440277ada1341614b4c1484c4), (20, 0x4348a78541341045b530434e4),
    (20, 0x440277ada1590c14b4c1484c4), (20, 0x440277988d304c44c16d4b564), (20, 0x440277988d3056d490cd4b564),
    (20, 0x440277ada1341614056443564), (20, 0x440277988d304c44c16d404c4), (20, 0x440277988d304c4410cd404c4)
  ]⟩
]

theorem depthFiveMHBNGRepairs1_checked :
    depthFiveMHBNGRepairs1.all (CosetSolutionColumn.check depthFiveMHBNGUndo 20) = true := by
  rw [← CosetSolutionColumn.checkFast_eq depthFiveMHBNGUndo 20]
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
