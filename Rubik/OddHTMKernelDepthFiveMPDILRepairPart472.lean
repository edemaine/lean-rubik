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

def depthFiveMPDILProjectedRepairs472 : List CosetProjectedSolutionColumn := [
  ⟨⟨39265, 125, #v[
    (20, 0x42cb170521235246a48b81104), (20, 0x42cb17050d8052d0a02623524), (20, 0x42cb17050d09829091a44c104),
    (20, 0x42cb1704cd804c16ac2824164), (20, 0x42cb17050d098286c02d49124), (20, 0x42cb170561240d00ae0924164),
    (20, 0x42cb1705212350d0a5ab23524), (20, 0x42cb1704cd805700ae08690c4), (20, 0x42cb1704cd805700ae0924164),
    (20, 0x42cb1704d00a0266c03059164), (20, 0x42cb1704cd805700982824164), (20, 0x42cb171830584d05060609887)
  ]⟩, #v[52, 49, 44, 41, 31, 28, 20, 23], #v[3, 5, 10, 8, 18, 47, 26, 39]⟩,
  ⟨⟨39265, 16024, #v[
    (19, 0x2d037b028685215910d5b48d), (20, 0x5a06f604c143427590cd2348b), (19, 0x2d037b028685105b5013348d),
    (19, 0x2d037b02b811a1591045b426), (20, 0x5a06f604c13282d8188868486), (19, 0x2d037b0260a48d4b4c1685a6),
    (19, 0x2d037b0260a08d82e082360b), (19, 0x2d037b0260a601219a968486), (20, 0x5a06f604c13282d82da968486),
    (20, 0x5a06f604c1411b0305100910a), (20, 0x5a06f604c1434290a14d2348b), (19, 0x2d037b0260a1a14416d2348b)
  ]⟩, #v[52, 49, 44, 41, 31, 28, 20, 23], #v[10, 8, 3, 26, 39, 47, 18, 5]⟩,
  ⟨⟨39265, 16264, #v[
    (19, 0x2d037b02680561490d04c090), (20, 0x5a06f604ca22e012248680488), (19, 0x2d037b0280ada12220b80488),
    (19, 0x2d037b02969201490c44c028), (20, 0x5a06f604d009d24441704c090), (19, 0x2d037b0280988d825a623609),
    (19, 0x2d037b026804cd410d04c090), (19, 0x2d037b026804cd4c0c144090), (20, 0x5a06f604c4804ed410d00ac29),
    (20, 0x5a06f604d00ac26541704c090), (20, 0x5a06f604c4804ed4c1700ac29), (19, 0x2d037b026804cd4c1704c090)
  ]⟩, #v[52, 49, 44, 41, 31, 28, 20, 23], #v[10, 8, 26, 5, 39, 47, 18, 3]⟩,
  ⟨⟨39266, 8963, #v[
    (20, 0x42caf7056454101591a14050d), (20, 0x22d037b08a098886988821827), (20, 0x5a0af622080988b0a08623510),
    (20, 0x5a0af622080adab821a668530), (20, 0x5a0af62208098866a20b23510), (20, 0x5a0af622080988b0a08b68530),
    (20, 0x5a0af624286ac866a20b23510), (20, 0x5a0af622080adab8248623510), (20, 0x5a0af622080ada60a08b68530),
    (20, 0x5a0af622096ac8b0a08b68530), (20, 0x5a0af622080adab8248b68530), (20, 0x5a0af622096ac866a20b23510)
  ]⟩, #v[52, 49, 44, 41, 31, 23, 28, 20], #v[5, 39, 18, 3, 26, 47, 8, 10]⟩,
  ⟨⟨39266, 9612, #v[
    (20, 0x42cb1705104b430341643c170), (20, 0x42cb17050d5402b69824590d0), (20, 0x42cb170521434303410153510),
    (20, 0x42cb17050d5402622c2434170), (20, 0x42cb17052143430341643c170), (20, 0x42cb17050d5402b6adb0310d0),
    (20, 0x42caf70504305044052159170), (20, 0x42cb17050d5402622c24590d0), (20, 0x42cb170510406043111050530),
    (20, 0x42cb17050d3b486099b0310d0), (20, 0x42cb17052143430590c43c170), (20, 0x42cb17050d54026219b05c170)
  ]⟩, #v[52, 49, 44, 41, 31, 23, 28, 20], #v[5, 47, 18, 10, 39, 26, 8, 3]⟩,
  ⟨⟨39266, 21686, #v[
    (20, 0x5a0b1604c13408d490cd510cd), (20, 0x5a0b1604c13408d491015410d), (20, 0x5a0b1604c13408d435105112d),
    (20, 0xa1638b8e43110d34161511ab), (20, 0x5a0b1605705b430440c45416d), (20, 0xa1638b941305215b4d053426),
    (20, 0x5a0b160570311a14b5105112d), (20, 0xa1638b8e43110d340cd3b426), (20, 0x5a0b160570311a1405043c10d),
    (20, 0xa1638b8e4311243056d3b426), (20, 0xa1638b8e45b5015b564391ab), (20, 0x5a0b1604c13408d434c13c16d)
  ]⟩, #v[52, 49, 44, 41, 31, 23, 28, 20], #v[18, 10, 8, 39, 5, 3, 26, 47]⟩
]

def depthFiveMPDILRepairs472 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs472.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs472_checked :
    depthFiveMPDILProjectedRepairs472.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs472_checked :
    depthFiveMPDILRepairs472.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs472_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
