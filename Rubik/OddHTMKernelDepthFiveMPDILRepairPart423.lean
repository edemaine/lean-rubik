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

def depthFiveMPDILProjectedRepairs423 : List CosetProjectedSolutionColumn := [
  ⟨⟨35250, 2807, #v[
    (20, 0x42caf71a0622030485100a1a6), (20, 0x42caf72c866a43044104825a6), (20, 0x42caf71a06225a1405100a1a6),
    (20, 0x42caf71a062203044104825a6), (20, 0x42caf71a0b6a2044c1300a1a6), (20, 0x42caf71a0622030441300a1a6),
    (20, 0x42caf71a0622030485100a48b), (20, 0x42caf71a0622030441300a48b), (20, 0x42caf71a06225a14b5016a08b),
    (20, 0x42caf71a0b6a43044104825a6), (20, 0x5a0b16182d819a80ae068202b), (20, 0x42caf71a0b6a430441300a1a6)
  ]⟩, #v[49, 52, 23, 20, 28, 44, 31, 41], #v[3, 18, 47, 5, 8, 10, 26, 39]⟩,
  ⟨⟨35250, 4660, #v[
    (20, 0x5a07161101434c44110459164), (20, 0x5a0716112d4c0c14052d31164), (20, 0x5a07161101434c44c121334c4),
    (20, 0x5a0716112d410d04852d5b4c4), (20, 0x5a071611014356d4350d31164), (20, 0x5a07161101490d04852d5b4c4),
    (20, 0x5a0716112d410d048501334c4), (20, 0x5a0716112d4c17048501334c4), (20, 0x42caf71a080b5504412d0a828),
    (20, 0x5a0716112d4c0c14052d5b4c4), (20, 0x5a0716112d4c1704852d5b4c4), (20, 0x5a07161101490d044121334c4)
  ]⟩, #v[49, 52, 23, 20, 28, 44, 31, 41], #v[3, 47, 18, 5, 8, 10, 39, 26]⟩,
  ⟨⟨35250, 19722, #v[
    (20, 0x5a06f6112169da609e080b430), (20, 0x5a06f6112169da881c260b430), (20, 0x5a06f610c13c121386080b430),
    (20, 0x5a06f6110d390cd3b4292342d), (20, 0x5a06f610c153524506080b430), (20, 0x5a06f611213b5703c0890b430),
    (20, 0x5a06f6110d21c8b0a9a82342d), (20, 0x5a06f611213b4c1386080b430), (20, 0x5a06f6110d504d0534292342d),
    (20, 0x5a06f61121540c4506080b430), (20, 0x5a06f610c13c1103c0890b430), (20, 0x5a06f6112169da909dab0b430)
  ]⟩, #v[49, 52, 23, 20, 28, 44, 31, 41], #v[10, 47, 18, 8, 5, 26, 39, 3]⟩,
  ⟨⟨35250, 20504, #v[
    (20, 0x5a06f611103352d310cd0ada6), (20, 0x5a06f611215b501585646ac8b), (20, 0x5a06f6111033501585646ac8b),
    (20, 0x5a06f61110585105c0c46ac8b), (20, 0x5a06f61110585105c16d0988b), (20, 0x5a06f611213110d31161819a6),
    (20, 0x5a06f6111058510305646ac8b), (20, 0x5a06f61824440cd505705112d), (20, 0x5a06f61110585105c16d0ada6),
    (20, 0x5a06f6111033501334c1819a6), (20, 0x5a06f611103352d31161819a6), (20, 0x5a06f618244856d505705112d)
  ]⟩, #v[49, 52, 23, 20, 28, 44, 31, 41], #v[18, 5, 3, 47, 26, 39, 8, 10]⟩,
  ⟨⟨35253, 28003, #v[
    (20, 0x5a06f6202824130484903c161), (20, 0x42cb1704e44848d21a096ada6), (20, 0x42cb1704cd4c0c16848881da6),
    (20, 0x5a06f625a880521490e16c0c1), (20, 0x5a06f6202824104485416c0c1), (20, 0x5a06f6202980521404903c161),
    (20, 0x5a06f6202980521490e16c0c1), (20, 0x5a06f62028241044048d54161), (20, 0x42cb17052d226013120722e06),
    (20, 0x5a06f6202980510405416c0c1), (20, 0x5a06f625a880510484903c161), (20, 0x5a06f6202824130405416c0c1)
  ]⟩, #v[49, 52, 23, 20, 28, 31, 41, 44], #v[26, 18, 47, 5, 8, 3, 10, 39]⟩
]

def depthFiveMPDILRepairs423 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs423.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs423_checked :
    depthFiveMPDILProjectedRepairs423.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs423_checked :
    depthFiveMPDILRepairs423.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs423_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
