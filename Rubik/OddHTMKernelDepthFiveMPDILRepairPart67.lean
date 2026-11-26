module

public import Rubik.OddHTMKernelDepthFiveMPDILRepairModel
public import Rubik.OddHTMProjectedCosetWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMPDILProjectedRepairs67 : List CosetProjectedSolutionColumn := [
  ⟨⟨5239, 11537, #v[
    (19, 0x2d037b08d335504b5216a20b), (19, 0x2d037b08d334ed411016a20b), (19, 0x2d037b08d33550405300a086),
    (19, 0x2d037b08d33550405300a60b), (19, 0x2d037b08d58544485300a086), (19, 0x2d037b1015b429829ab81a01),
    (19, 0x2d037b08d49121510c16a20b), (19, 0x2d037b08d334ed4c12482486), (19, 0x2d037b08d335504050482486),
    (19, 0x2d037b08d43504391700a60b), (19, 0x2d037b08d335504b5100a086), (19, 0x2d037b08d43504390c16a20b)
  ]⟩, #v[23, 20, 31, 49, 44, 41, 52, 28], #v[8, 10, 3, 5, 39, 47, 26, 18]⟩,
  ⟨⟨5239, 11541, #v[
    (19, 0x2d037b02d435505b56469a09), (19, 0x2d037b0c44b4896a60781a04), (19, 0x2d037b02d334c13853022e09),
    (19, 0x2d037b02d435503117022e09), (19, 0x2d037b02d335705352182c28), (19, 0x2d037b02d334c13853021828),
    (19, 0x2d037b02d335705351021828), (19, 0x2d037b02d491415917021828), (19, 0x2d037b02d43550310c182c28),
    (19, 0x2d037b02d334c15110182c28), (19, 0x2d037b02d585645050469a09), (19, 0x2d037b02d334c13850469a09)
  ]⟩, #v[23, 20, 31, 49, 44, 41, 52, 28], #v[8, 10, 3, 5, 47, 39, 18, 26]⟩,
  ⟨⟨5239, 24306, #v[
    (19, 0x2d037b0303052d22da76a1a9), (19, 0x2d037b0305c1100ae0a6a488), (19, 0x2d037b0305c1216ac2a22088),
    (20, 0x5a06f604ed3b521404c46ada9), (20, 0x5a06f604d03110150608819aa), (20, 0x5a06f604d03112d3c089819aa),
    (20, 0x5a06f604d03112d5342969a07), (19, 0x2d037b0305c1100ae0a6a1a9), (19, 0x2d037b03030501699a76a488),
    (19, 0x2d037b0303052d2188722088), (19, 0x2d037b03030501699a76a1a9), (19, 0x2d037b030305016ac2a22088)
  ]⟩, #v[23, 20, 31, 49, 44, 41, 52, 28], #v[18, 39, 5, 26, 47, 10, 8, 3]⟩,
  ⟨⟨5239, 29142, #v[
    (19, 0x2d037b0c1505246ada82352d), (19, 0x2d037b0c13911022c888110d), (19, 0x2d037b0c1505246ada98110d),
    (19, 0x2d037b0c150524698888110d), (20, 0x5a06f6182721d646ada98110d), (19, 0x2d037b17054101818292352d),
    (19, 0x2d037b0c15050d099a82352d), (19, 0x2d037b1703b5046ada98110d), (19, 0x2d037b0c15050d099a98110d),
    (19, 0x2d037b0c15050d0ac292352d), (19, 0x2d037b1703b53022c888110d), (19, 0x2d037b1703b504698888110d)
  ]⟩, #v[23, 20, 31, 49, 44, 41, 52, 28], #v[26, 39, 18, 47, 3, 8, 5, 10]⟩,
  ⟨⟨5239, 40225, #v[
    (19, 0x2d037b02d340cd4c0296a5a7), (20, 0x5a06f605a6819a980501329a7), (19, 0x2d037b02d340cd412088260a),
    (20, 0x5a06f605a6821504b4898260a), (19, 0x2d037b02d590c1492088260a), (19, 0x2d037b02d34161492088260a),
    (19, 0x2d037b02d590c143488221a7), (20, 0x5a06f605a7484c4485a86a5a7), (19, 0x2d037b02d340cd412090a20a),
    (19, 0x2d037b02d591704b488221a7), (19, 0x2d037b02d340cd4c0280a20a), (19, 0x2d037b02d3416143488221a7)
  ]⟩, #v[23, 20, 31, 49, 44, 41, 52, 28], #v[47, 3, 5, 18, 10, 26, 8, 39]⟩
]

def depthFiveMPDILRepairs67 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs67.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs67_checked :
    depthFiveMPDILProjectedRepairs67.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs67_checked :
    depthFiveMPDILRepairs67.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs67_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
