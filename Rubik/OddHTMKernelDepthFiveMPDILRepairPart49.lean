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

def depthFiveMPDILProjectedRepairs49 : List CosetProjectedSolutionColumn := [
  ⟨⟨3600, 24190, #v[
    (20, 0x5a06f64141491046a2068188d), (20, 0x42cb17050433521534c4821a4), (20, 0x5a06f640e44852d0a6068188d),
    (20, 0x5a06f640e4441102202b8188d), (20, 0x5a06f64141435246a2068188d), (20, 0x5a06f640e444110220260ac8d),
    (20, 0x42cb170504584cd39104821a4), (20, 0x42cb1705043356d5052d225a4), (20, 0x42cb170504334c45350d225a4),
    (20, 0x5a06f640e444110225ab0ac8d), (20, 0x5a06f640e448501821ab0ac8d), (20, 0x42cb1705303116453524821a4)
  ]⟩, #v[20, 49, 28, 31, 41, 44, 23, 52], #v[18, 39, 26, 8, 47, 3, 5, 10]⟩,
  ⟨⟨3600, 26486, #v[
    (20, 0x5a06f605104356d485b04914d), (20, 0x5a06f60521411644b4244114d), (20, 0x5a06f60510434c4405b04914d),
    (20, 0x5a06f60521410d0491b0484ed), (20, 0x5a06f605104356d44024404ed), (20, 0x5a06f60510490d0491b0484ed),
    (20, 0x5a06f60510434c44b4244114d), (20, 0x5a06f60521410d0434244114d), (20, 0x5a06f605a609e01334d04b564),
    (20, 0x5a06f60510491644b4244114d), (20, 0x5a06f605214c0c1411b0484ed), (20, 0x5a06f605a88056138504484c4)
  ]⟩, #v[20, 49, 28, 31, 41, 44, 23, 52], #v[26, 8, 39, 5, 10, 18, 3, 47]⟩,
  ⟨⟨3600, 30027, #v[
    (19, 0x2d037b0c4305504c02a2182b), (19, 0x2d037b0c4304ed405a769a06), (19, 0x2d037b0c4304ed405aa82c2b),
    (19, 0x2d037b0c4304ed4b4872182b), (19, 0x2d037b0c4490ed585aa82c2b), (19, 0x2d037b0c4435443120782c2b),
    (19, 0x2d037b0c4434e1305aa82c2b), (19, 0x2d037b0c4305504c02a22e06), (19, 0x2d037b0c4434e1305a769a06),
    (19, 0x2d037b0c4304ed4b48722e06), (19, 0x2d037b16d340e14402a2182b), (19, 0x2d037b16d404f05920a69a06)
  ]⟩, #v[20, 49, 28, 31, 41, 44, 23, 52], #v[26, 47, 39, 18, 10, 8, 5, 3]⟩,
  ⟨⟨3600, 33144, #v[
    (20, 0x5a0af620860c14d3348a099a6), (20, 0x5a071604866a824334c44c164), (20, 0x5a0af620860c14d3348722c8b),
    (20, 0x5a0b161101825a981c2b81a01), (20, 0x5a0af6208b810e43120a6ada6), (20, 0x5a0af62606685443120a6ada6),
    (20, 0x5a0af6208b81141305a76988b), (20, 0x42caf719a1311a809c304c124), (20, 0x5a0af620860c0f05920a6988b),
    (20, 0x5a0af620860c0f03402a22c8b), (20, 0x5a0af620860c0f05920a6ada6), (20, 0x5a0af620860c0f034027099a6)
  ]⟩, #v[20, 49, 28, 31, 41, 44, 23, 52], #v[39, 26, 8, 18, 10, 5, 3, 47]⟩,
  ⟨⟨3600, 34436, #v[
    (19, 0x2d037b0c1434e431207825a6), (19, 0x2d037b0c1490f059207825a6), (19, 0x2d037b0c1310ed4120a6a08b),
    (19, 0x2d037b0c14914d3348a0a48b), (19, 0x2d037b0c1490f0340270a1a6), (19, 0x2d037b0c1434e43120a6a08b),
    (19, 0x2d037b0c1310ed41207825a6), (19, 0x2d037b0c1311504b48a0a1a6), (19, 0x2d037b0c1310ed4c0270a48b),
    (19, 0x2d037b0c1310ed4c0270a1a6), (19, 0x2d037b0c15b4e14348a0a1a6), (19, 0x2d037b0c1311504b48a0a48b)
  ]⟩, #v[20, 49, 28, 31, 41, 44, 23, 52], #v[39, 3, 5, 47, 10, 8, 26, 18]⟩,
  ⟨⟨3600, 38675, #v[
    (20, 0x5a06f605a80988822e0480561), (20, 0x5a06f6188b691415c14d2188b), (20, 0x5a06f605a96ac8822e0480561),
    (20, 0x5a06f61886240f059141699a6), (20, 0x5a06f605a80ada86ac8d240c1), (20, 0x5a06f6060b0a1a62220181104),
    (20, 0x5a06f61888811415b4ed0a48b), (20, 0x5a06f605a969a090988d240c1), (20, 0x5a06f61886240f03414d2188b),
    (20, 0x5a06f606066a6060a49023524), (20, 0x5a06f605a80ada922e0480561), (20, 0x5a06f618890c0f0584e1825a6)
  ]⟩, #v[20, 49, 28, 31, 41, 44, 23, 52], #v[47, 26, 39, 18, 5, 3, 10, 8]⟩
]

def depthFiveMPDILRepairs49 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs49.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs49_checked :
    depthFiveMPDILProjectedRepairs49.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs49_checked :
    depthFiveMPDILRepairs49.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs49_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
