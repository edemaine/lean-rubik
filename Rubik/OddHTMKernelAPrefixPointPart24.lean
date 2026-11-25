module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for positions in the A coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixPointWords192 : List CosetSolutionWord := [
  ⟨(40163, 3043, 10), 17, 0x5851123151444f05454c⟩,
  ⟨(40163, 7948, 0), 17, 0xa0c0b0506072ae0d5b4e1⟩,
  ⟨(40163, 7948, 2), 17, 0x103920a1b46b2ac892b429⟩,
  ⟨(40163, 7948, 3), 17, 0x70b4ad385aa29a0d340e4⟩,
  ⟨(40163, 7948, 5), 17, 0x60200a6a0681a9aa09889⟩,
  ⟨(40163, 7948, 6), 17, 0x601a0a1986819e0709889⟩,
  ⟨(40163, 7948, 7), 17, 0x24056f238ef5bd503bcee⟩,
  ⟨(40163, 7948, 9), 17, 0x601a0a198681854d3ae08⟩,
  ⟨(40163, 7948, 10), 17, 0x601a0a198681a9aa09889⟩,
  ⟨(40163, 7948, 11), 17, 0xa0c0b0506072988134141⟩,
  ⟨(40163, 20587, 6), 17, 0x8034e1494ca29a02684f0⟩,
  ⟨(40163, 22684, 9), 17, 0xb1354130d271a60068550⟩
]

private theorem aPrefixPointWords192_checked : aPrefixPointWords192.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart24 : List CosetSolutionWord :=
  aPrefixPointWords192

theorem aPrefixPointWordsPart24_checked : aPrefixPointWordsPart24.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [aPrefixPointWordsPart24,
    aPrefixPointWords192_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
