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

def depthFiveMPDILProjectedRepairs404 : List CosetProjectedSolutionColumn := [
  ⟨⟨34116, 3886, #v[
    (20, 0x42caf711b0310c1434c15b48a), (20, 0x42caf711b0310c1491615b48a), (20, 0x42caf711b0310c1490cd34027),
    (20, 0x42caf711b031170404d03348a), (20, 0x42caf721a13410d226015c0ed), (20, 0x42caf711b0311704b4c15b48a),
    (20, 0x42caf711b0310c1435703348a), (20, 0x42caf711b0311704b5703348a), (20, 0x42caf711b05b4d04b4c15b48a),
    (20, 0x42caf721a1591016a490340ed), (20, 0x42caf711b05b564484d03348a), (20, 0x5a0b16182d30501240d04c0e1)
  ]⟩, #v[49, 20, 41, 28, 23, 44, 31, 52], #v[3, 39, 18, 8, 47, 10, 5, 26]⟩,
  ⟨⟨34116, 22879, #v[
    (20, 0x42cb1704c46ac2a0b4c1821ab), (20, 0x42cb1704cd334e12408b22426), (20, 0x42cb1704cd5854d806060a1ab),
    (20, 0x42cb1704cd43427225a881824), (20, 0x42cb1705613054d8060b825ab), (20, 0x42cb1704cd43427225a90ac24),
    (20, 0x42cb1704c4699a7804d022026), (20, 0x42cb1704c4699aa69161821ab), (20, 0x42cb1704c4699a7804d0225ab),
    (20, 0x42cb1704cd334e12408682026), (20, 0x42cb1704c46ac27240c46a426), (20, 0x42cb1704cd335412342b0a1ab)
  ]⟩, #v[49, 20, 41, 28, 23, 44, 31, 52], #v[18, 3, 39, 8, 26, 5, 47, 10]⟩,
  ⟨⟨34116, 23939, #v[
    (20, 0x42cb1722080a0270c1100adaa), (20, 0x42cb1722080a5a60c0c459206), (20, 0x42cb1722080a026810cd31206),
    (20, 0x42cb1722096a48b0c0c459206), (20, 0x42cb1722080a5a76850169a07), (20, 0x42cb1722096a486684d05c02b),
    (20, 0x42cb1722080a0270c12169a07), (20, 0x42cb1722096a48723524819aa), (20, 0x42cb1722080a02a2350d22e07),
    (20, 0x42cb1722096a1a76852d22e07), (20, 0x42cb1722080a02b235705c02b), (20, 0x42cb1724286a1a76852d22e07)
  ]⟩, #v[49, 20, 41, 28, 23, 44, 31, 52], #v[18, 39, 10, 26, 8, 47, 3, 5]⟩,
  ⟨⟨34116, 24150, #v[
    (20, 0x5a06f61c286988a240c469a08), (20, 0x5a06f61c2921a07690cd09889), (20, 0x5a06f6288882e07690cd09889),
    (20, 0x5a06f6288882e0a805646ac89), (20, 0x5a06f61c286988a240c46ac89), (20, 0x5a06f61c286988a2416d09889),
    (20, 0x5a06f61c286ada78056469a08), (20, 0x5a06f61c28698870b57022e08), (20, 0x5a06f61c2921a0a8056469a08),
    (20, 0x5a06f61c2921a0a805646ac89), (20, 0x5a06f6288882e0a8056469a08), (20, 0x5a06f61c286ada7804d022e08)
  ]⟩, #v[49, 20, 41, 28, 23, 44, 31, 52], #v[18, 39, 26, 3, 8, 10, 5, 47]⟩,
  ⟨⟨34116, 27290, #v[
    (20, 0x5a06f61888218270b56d4b54d), (20, 0x5a06f6188822e07804cd4b54d), (20, 0x5a06f61889819a7690d04c0ed),
    (20, 0x5a06f6188982c2a240c1440ed), (20, 0x5a06f61889819aa804cd4b54d), (20, 0x5a06f62da9218270b4c44354d),
    (20, 0x5a06f61889819a7691644354d), (20, 0x5a06f618882182a240c1440ed), (20, 0x5a06f6188822e0780561440ed),
    (20, 0x5a06f61888218270b4c44354d), (20, 0x5a06f6188822e0a690d04c0ed), (20, 0x5a06f618882182a241704c0ed)
  ]⟩, #v[49, 20, 41, 28, 23, 44, 31, 52], #v[26, 10, 47, 3, 18, 39, 5, 8]⟩,
  ⟨⟨34116, 28865, #v[
    (20, 0x42cb1712060c10d5c13022607), (20, 0x42cb17110133524821a431207), (20, 0x42cb17402b6a4248188922087),
    (20, 0x42cb1711013350d225a431207), (20, 0x42cb171101585016a201305aa), (20, 0x42cb1711043402722db00ada8),
    (20, 0x42cb1711013350d2202d585aa), (20, 0x42cb17112d311300a601305aa), (20, 0x42cb171104592076ac24819a8),
    (20, 0x42cb171101335248249059207), (20, 0x42cb171130305aa6ac24819a8), (20, 0x42cb171101585016a42d585aa)
  ]⟩, #v[49, 20, 41, 28, 23, 44, 31, 52], #v[26, 39, 8, 3, 5, 47, 10, 18]⟩
]

def depthFiveMPDILRepairs404 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs404.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs404_checked :
    depthFiveMPDILProjectedRepairs404.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs404_checked :
    depthFiveMPDILRepairs404.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs404_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
