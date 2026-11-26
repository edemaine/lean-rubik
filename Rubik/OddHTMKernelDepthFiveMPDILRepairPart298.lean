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

def depthFiveMPDILProjectedRepairs298 : List CosetProjectedSolutionColumn := [
  ⟨⟨25149, 368, #v[
    (20, 0x5a06f62090440e4440270a60b), (20, 0x5a06f620903114d3348a0a086), (20, 0x5a06f62090484f04b48a0a60b),
    (20, 0x5a06f62090441414920782486), (20, 0x5a06f62090310f0340270a60b), (20, 0x5a06f620904854d4c0270a086),
    (20, 0x5a06f62090310f0340270a086), (20, 0x5a06f62090484f0405aa82486), (20, 0x5a06f62090310f05920a6a20b),
    (20, 0x5a06f620903114d3348a0a60b), (20, 0x5a06f62090440e4485a76a20b), (20, 0x5a06f620905b4e43120782486)
  ]⟩, #v[41, 52, 23, 44, 28, 49, 20, 31], #v[3, 5, 26, 10, 8, 39, 18, 47]⟩,
  ⟨⟨25149, 2324, #v[
    (19, 0x2d037b02621827690c45b524), (19, 0x2d037b026221a4311444b524), (19, 0x2d037b02622e0a240d059104),
    (19, 0x2d037b02622490435103b564), (19, 0x2d037b026221a4310e141104), (19, 0x2d037b02621827690c431104),
    (20, 0x5a06f604c4305500982851104), (19, 0x2d037b026221a440504384c4), (19, 0x2d037b026224903415043524),
    (19, 0x2d037b0262182a8057059104), (19, 0x2d037b026224903415049104), (19, 0x2d037b02b6a5a4405303b564)
  ]⟩, #v[41, 52, 23, 44, 28, 49, 20, 31], #v[3, 18, 10, 5, 47, 39, 26, 8]⟩,
  ⟨⟨25149, 3890, #v[
    (20, 0x5a06f604e18208b825a66852d), (20, 0x5a0af610c123504410f05c0c1), (20, 0x5a06f604e1826066a0862350d),
    (20, 0x5a06f605446a0262220b2350d), (20, 0x5a06f604e1820860a4862350d), (20, 0x5a06f604e1820860a1a66852d),
    (20, 0x5a0af610c1235305c0e440561), (20, 0x5a0af61161440c43860b0a02d), (20, 0x5a06f604e1820860a48b6852d),
    (20, 0x5a06f605446a02b6a08b6852d), (20, 0x5a06f605446a5a6825a66852d), (20, 0x5a06f604e1826066a08b6852d)
  ]⟩, #v[41, 52, 23, 44, 28, 49, 20, 31], #v[3, 39, 18, 26, 8, 5, 10, 47]⟩,
  ⟨⟨25149, 11312, #v[
    (19, 0x2d037b02d5910d0a026804d0), (20, 0x5a06f605a74852182426804d0), (20, 0x5a06f605705b5103048d404f0),
    (19, 0x2d037b02d341046a1a60b570), (19, 0x2d037b02d591246a1ab804d0), (19, 0x2d037b02d341046a1ab804d0),
    (20, 0x5a06f605ab21d6182426804d0), (20, 0x5a06f604c13410d5b60449150), (19, 0x2d037b02d591246a48b0b570),
    (19, 0x2d037b02d341046a48b0b570), (20, 0x5a06f604c13410d3049041150), (20, 0x5a06f604f0311a6684c14910d)
  ]⟩, #v[41, 52, 23, 44, 28, 49, 20, 31], #v[8, 3, 39, 18, 26, 5, 10, 47]⟩,
  ⟨⟨25149, 39242, #v[
    (19, 0x2d037b08922c2d5c12d0a430), (20, 0x5a06f6110d3a5a4585246a030), (19, 0x2d037b08922c2d305246a030),
    (19, 0x2d037b0886982d305246a030), (19, 0x2d037b089219a45850d0a430), (19, 0x2d037b0886982d5c12d0a430),
    (20, 0x5a06f6110d5c027485246a030), (19, 0x2d037b0886ae013412d0a430), (20, 0x5a06f6110d5c0268203032830),
    (19, 0x2d037b0886982d3050d0a430), (20, 0x5a06f610ca82da4585246a030), (19, 0x2d037b089219a4585246a030)
  ]⟩, #v[41, 52, 23, 44, 28, 49, 20, 31], #v[47, 39, 26, 10, 18, 5, 8, 3]⟩,
  ⟨⟨25154, 2657, #v[
    (20, 0x5a06f611a4304c46ac8d33570), (20, 0x42cb171c866ae0b09c2d5c170), (20, 0x5a06f620305b42b68570090cd),
    (20, 0x5a06f611a43056d0ada1304d0), (20, 0x5a06f611a45c0cd0988d33570), (20, 0x5a06f611a4304c469a045b570),
    (20, 0x42cb170490312090b524305ab), (20, 0x42cb172e090ac2d821a122204), (20, 0x5a06f611a45c0cd0988d584d0),
    (20, 0x5a06f611a43056d0988d584d0), (20, 0x42cb1721b022da96c08b82da4), (20, 0x5a06f6348d5c0d0219a15b570)
  ]⟩, #v[41, 52, 23, 49, 20, 31, 44, 28], #v[3, 18, 39, 10, 8, 47, 26, 5]⟩
]

def depthFiveMPDILRepairs298 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs298.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs298_checked :
    depthFiveMPDILProjectedRepairs298.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs298_checked :
    depthFiveMPDILRepairs298.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs298_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
