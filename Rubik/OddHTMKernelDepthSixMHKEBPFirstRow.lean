module

public import Rubik.OddHTMKernelDepthSixMHKEBPSampleRepairs
public import Rubik.OddHTMKernelCosetEntryGeometry
public import Rubik.OddHTMKernelCosetMaskedCover
public import Rubik.OddHTMKernelFastRepairLanes
public import Rubik.OddHTMRoutedMDMLMLayer14

/-! A full MHKEBP corner row uses whole subgroup columns and checked repairs. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthSixMHKEBPFirstRowEntries : Vector CosetEntryGeometry 38 := #v[
  ⟨⟨[17, 7, 10, 1, 4, 14], []⟩, #v[0, 1, 2, 3, 4, 5, 6, 7], [], 0⟩,
  ⟨⟨[15, 7, 10, 1, 4, 14], [0, 1, 3, 6, 9, 0, 1, 3, 6]⟩, #v[6, 1, 4, 3, 2, 5, 0, 7], [8], 4⟩,
  ⟨⟨[17, 7, 10, 1, 4, 12], [8]⟩, #v[0, 7, 2, 5, 4, 3, 6, 1], [8], 4⟩,
  ⟨⟨[15, 7, 10, 1, 4, 12], [0, 1, 3, 6, 8, 0, 1, 3, 6, 9]⟩, #v[6, 7, 4, 5, 2, 3, 0, 1], [], 0⟩,
  ⟨⟨[14, 7, 10, 1, 4, 17], [0, 1, 3, 6, 8, 0, 1, 3, 6, 8]⟩, #v[0, 1, 2, 3, 4, 5, 6, 7], [8, 9], 16⟩,
  ⟨⟨[12, 7, 10, 1, 4, 15], [8, 9]⟩, #v[6, 7, 4, 5, 2, 3, 0, 1], [8, 9], 16⟩,
  ⟨⟨[1, 17, 7, 10, 1, 4, 14], [0, 3, 8, 3, 9, 1, 9, 0, 3, 8, 3]⟩, #v[0, 1, 7, 6, 4, 5, 3, 2], [1], 2⟩,
  ⟨⟨[4, 17, 7, 10, 1, 4, 14], [0, 3, 8, 6, 8, 1, 8, 1, 3, 9, 6]⟩, #v[5, 4, 2, 3, 1, 0, 6, 7], [0], 18⟩,
  ⟨⟨[7, 17, 7, 10, 1, 4, 14], [1, 8, 0, 3, 9, 3, 9, 0, 8, 1, 6]⟩, #v[3, 2, 1, 0, 4, 5, 6, 7], [9, 6, 9], 0⟩,
  ⟨⟨[10, 17, 7, 10, 1, 4, 14], [0, 8, 0, 3, 8, 3, 8, 1, 9, 1, 3]⟩, #v[0, 1, 2, 3, 7, 6, 5, 4], [9, 3, 9], 0⟩,
  ⟨⟨[13, 17, 7, 10, 1, 4, 14], [0, 1, 3, 6, 8, 0, 1, 3, 6]⟩, #v[0, 7, 2, 5, 4, 3, 6, 1], [9], 12⟩,
  ⟨⟨[1, 15, 7, 10, 1, 4, 14], [4, 5, 0, 9, 0, 9, 2, 7, 8, 1]⟩, #v[6, 1, 7, 0, 2, 5, 3, 4], [1, 8], 3⟩,
  ⟨⟨[4, 15, 7, 10, 1, 4, 14], [4, 5, 1, 9, 1, 9, 2, 7, 8, 0]⟩, #v[5, 2, 4, 3, 1, 6, 0, 7], [0, 8], 10⟩,
  ⟨⟨[7, 15, 7, 10, 1, 4, 14], [3, 0, 8, 2, 7, 8, 1, 9, 1, 4, 5, 0]⟩, #v[3, 4, 1, 6, 2, 5, 0, 7], [8, 9, 6, 9], 4⟩,
  ⟨⟨[10, 15, 7, 10, 1, 4, 14], [3, 0, 8, 4, 5, 9, 1, 9, 0, 2, 7, 0]⟩, #v[6, 1, 4, 3, 7, 0, 5, 2], [8, 9, 3, 9], 4⟩,
  ⟨⟨[17, 7, 10, 13, 1, 4, 14], [0, 3, 8, 1, 4, 5, 9, 1, 4, 5, 9]⟩, #v[6, 1, 4, 3, 2, 5, 0, 7], [], 16⟩,
  ⟨⟨[15, 7, 10, 13, 1, 4, 14], [0, 3, 9, 1, 2, 7, 8, 1, 2, 7]⟩, #v[0, 1, 2, 3, 4, 5, 6, 7], [8], 12⟩,
  ⟨⟨[17, 7, 10, 16, 1, 4, 14], [0, 3, 8, 1, 4, 5, 9, 1, 4, 5, 8]⟩, #v[0, 7, 2, 5, 4, 3, 6, 1], [8, 9], 0⟩,
  ⟨⟨[15, 7, 10, 16, 1, 4, 14], [0, 3, 8, 0, 8, 3, 0, 3, 9, 3, 9, 3]⟩, #v[6, 7, 4, 5, 2, 3, 0, 1], [9], 4⟩,
  ⟨⟨[17, 1, 4, 13, 7, 10, 14], [0, 3, 9, 1, 2, 7, 8, 1, 2, 7, 9]⟩, #v[6, 1, 4, 3, 2, 5, 0, 7], [8, 9], 0⟩,
  ⟨⟨[15, 1, 4, 13, 7, 10, 14], [0, 3, 8, 1, 4, 5, 9, 1, 4, 5]⟩, #v[0, 1, 2, 3, 4, 5, 6, 7], [9], 4⟩,
  ⟨⟨[17, 1, 4, 16, 7, 10, 14], [0, 3, 9, 1, 2, 7, 8, 1, 2, 7, 8]⟩, #v[0, 7, 2, 5, 4, 3, 6, 1], [], 16⟩,
  ⟨⟨[15, 1, 4, 16, 7, 10, 14], [0, 3, 8, 1, 4, 5, 9, 1, 4, 5, 8, 9]⟩, #v[6, 7, 4, 5, 2, 3, 0, 1], [8], 12⟩,
  ⟨⟨[1, 17, 7, 10, 1, 4, 12], [4, 5, 0, 9, 1, 8, 4, 5, 9, 0]⟩, #v[0, 7, 1, 6, 4, 3, 5, 2], [1, 8], 3⟩,
  ⟨⟨[4, 17, 7, 10, 1, 4, 12], [4, 5, 1, 9, 0, 8, 4, 5, 9, 1]⟩, #v[3, 4, 2, 5, 7, 0, 6, 1], [0, 8], 10⟩,
  ⟨⟨[7, 17, 7, 10, 1, 4, 12], [3, 0, 9, 4, 5, 9, 1, 9, 0, 4, 5, 1]⟩, #v[5, 2, 7, 0, 4, 3, 6, 1], [8, 9, 6, 9], 4⟩,
  ⟨⟨[10, 17, 7, 10, 1, 4, 12], [3, 0, 9, 2, 7, 8, 1, 9, 1, 2, 7, 1]⟩, #v[0, 7, 2, 5, 1, 6, 3, 4], [8, 9, 3, 9], 4⟩,
  ⟨⟨[1, 15, 7, 10, 1, 4, 12], [0, 3, 8, 6, 9, 1, 9, 0, 6, 8, 3]⟩, #v[6, 7, 1, 0, 2, 3, 5, 4], [1], 2⟩,
  ⟨⟨[4, 15, 7, 10, 1, 4, 12], [0, 3, 8, 3, 8, 1, 8, 1, 6, 9, 6]⟩, #v[3, 2, 4, 5, 7, 6, 0, 1], [0], 18⟩,
  ⟨⟨[7, 15, 7, 10, 1, 4, 12], [0, 8, 0, 3, 9, 3, 9, 0, 8, 0, 6]⟩, #v[5, 4, 7, 6, 2, 3, 0, 1], [9, 6, 9], 0⟩,
  ⟨⟨[10, 15, 7, 10, 1, 4, 12], [1, 8, 0, 3, 8, 3, 8, 1, 9, 0, 3]⟩, #v[6, 7, 4, 5, 1, 0, 3, 2], [9, 3, 9], 0⟩,
  ⟨⟨[13, 15, 7, 10, 1, 4, 12], [9]⟩, #v[6, 1, 4, 3, 2, 5, 0, 7], [9], 12⟩,
  ⟨⟨[1, 14, 7, 10, 1, 4, 17], [0, 3, 8, 3, 8, 1, 9, 0, 3, 9, 3]⟩, #v[0, 1, 7, 6, 4, 5, 3, 2], [1, 8, 9], 15⟩,
  ⟨⟨[4, 14, 7, 10, 1, 4, 17], [0, 3, 8, 6, 9, 1, 8, 1, 3, 8, 6]⟩, #v[5, 4, 2, 3, 1, 0, 6, 7], [0, 8, 9], 11⟩,
  ⟨⟨[7, 14, 7, 10, 1, 4, 17], [1, 8, 0, 3, 8, 3, 9, 0, 9, 1, 6]⟩, #v[3, 2, 1, 0, 4, 5, 6, 7], [8, 6, 9], 16⟩,
  ⟨⟨[1, 12, 7, 10, 1, 4, 15], [0, 3, 8, 6, 8, 1, 9, 0, 6, 9, 3]⟩, #v[6, 7, 1, 0, 2, 3, 5, 4], [1, 8, 9], 15⟩,
  ⟨⟨[4, 12, 7, 10, 1, 4, 15], [0, 3, 8, 3, 9, 1, 8, 1, 6, 8, 6]⟩, #v[3, 2, 4, 5, 7, 6, 0, 1], [0, 8, 9], 11⟩,
  ⟨⟨[7, 12, 7, 10, 1, 4, 15], [0, 8, 0, 3, 8, 3, 9, 0, 9, 0, 6]⟩, #v[5, 4, 7, 6, 2, 3, 0, 1], [8, 6, 9], 16⟩
]

def mhkebpFirstGeometry (j : Fin 38) : CosetEntryGeometry :=
  depthSixMHKEBPFirstRowEntries[j.val]

private theorem mhkebpFirstGeometry_checked (j : Fin 38) :
    (mhkebpFirstGeometry j).check depthSixMHKEBPBase 6 7 = true := by
  have all : (List.finRange 38).all (fun i =>
      (mhkebpFirstGeometry i).check depthSixMHKEBPBase 6 7) = true := by decide +kernel
  exact List.all_eq_true.mp all j (List.mem_finRange j)

def mhkebpFirstRadius (j : Fin 38) : Nat := 20 - (mhkebpFirstGeometry j).entry.moves.length

def mhkebpFirstPrior (j : Fin 38) (c : Fin 40320) : RawMixedRow :=
  if mhkebpFirstRadius j = 14 then mdmlmPhaseLayer14 c else mdmlmPhaseLayer13 c

private theorem mhkebpFirstRadius_cases (j : Fin 38) :
    mhkebpFirstRadius j = 14 ∨ mhkebpFirstRadius j = 13 := by
  have bounds := CosetEntryGeometry.length_bounds (mhkebpFirstGeometry_checked j)
  unfold mhkebpFirstRadius
  omega

private theorem mhkebpFirstFit (j : Fin 38) :
    (mhkebpFirstGeometry j).entry.moves.length + mhkebpFirstRadius j ≤ 20 := by
  have bounds := CosetEntryGeometry.length_bounds (mhkebpFirstGeometry_checked j)
  unfold mhkebpFirstRadius
  omega

private theorem mhkebpFirstPrior_sound (j : Fin 38) (c : Fin 40320) :
    (mhkebpFirstPrior j c).Sound (mhkebpFirstRadius j) c := by
  rcases mhkebpFirstRadius_cases j with radius | radius
  · simpa only [mhkebpFirstPrior, radius, ite_true] using mdmlmPhaseLayer14_sound c
  · simpa only [mhkebpFirstPrior, radius, show (13 : Nat) ≠ 14 by decide, ite_false] using
      mdmlmPhaseLayer13_sound c

def mhkebpFirstRowSources : List (CosetColumnSource 38 × Nat) := [
  (⟨0, 3173, 10, false, 803⟩, 0),
  (⟨1, 33173, 7, true, 1091⟩, 0),
  (⟨2, 1781, 10, false, 783⟩, 0),
  (⟨3, 31781, 4, false, 971⟩, 0),
  (⟨4, 3173, 10, false, 803⟩, 0),
  (⟨5, 31781, 4, false, 971⟩, 0),
  (⟨6, 3190, 14, false, 971⟩, 0),
  (⟨7, 28475, 0, true, 6087⟩, 0),
  (⟨8, 18275, 13, true, 6083⟩, 0),
  (⟨9, 4294, 10, false, 1408⟩, 0),
  (⟨10, 1781, 10, false, 783⟩, 0),
  (⟨11, 33190, 7, false, 783⟩, 0),
  (⟨12, 29356, 8, false, 2069⟩, 0),
  (⟨13, 18034, 7, false, 327⟩, 0),
  (⟨14, 34516, 4, false, 1408⟩, 0),
  (⟨15, 33173, 7, true, 1091⟩, 0),
  (⟨16, 3173, 10, false, 803⟩, 0),
  (⟨17, 1781, 10, false, 783⟩, 0),
  (⟨18, 31781, 4, false, 971⟩, 0),
  (⟨19, 33173, 7, true, 1091⟩, 0),
  (⟨20, 3173, 10, false, 803⟩, 0),
  (⟨21, 1781, 10, false, 783⟩, 0),
  (⟨22, 31781, 4, false, 971⟩, 0),
  (⟨23, 1798, 10, true, 1091⟩, 0),
  (⟨24, 17207, 11, false, 6201⟩, 0),
  (⟨25, 26927, 5, true, 6083⟩, 0),
  (⟨26, 4190, 10, false, 1015⟩, 0),
  (⟨27, 31798, 7, false, 803⟩, 0),
  (⟨28, 19418, 8, true, 1165⟩, 0),
  (⟨29, 26686, 14, false, 327⟩, 0),
  (⟨30, 34418, 4, false, 1015⟩, 0),
  (⟨31, 33173, 7, true, 1091⟩, 0),
  (⟨32, 3190, 14, false, 971⟩, 0),
  (⟨33, 28475, 0, true, 6087⟩, 0),
  (⟨34, 18275, 13, true, 6083⟩, 0),
  (⟨35, 31798, 7, false, 803⟩, 0),
  (⟨36, 19418, 8, true, 1165⟩, 0),
  (⟨37, 26686, 14, false, 327⟩, 0)
]

def mhkebpFirstRepairRecords : List Nat := [
  0x1a20f3a824604c44354482c8b690d4, 0x1a22f3a824604c4490ed22da6690d4, 0x1a24f3a8246056d4054d22da6690d4, 0x1a26f3a824604c4490ed2188b690d4,
  0x1a2913a8246051022e014120824134, 0x1a2af3a8246056d404f00ae0b24174, 0x1a2cf3a8246056d4054d2188b690d4, 0x1a2ef3a824604c44354482c8624174,
  0x1a30f3a824622016c104385a823434, 0x1a32f3a824604c4490ed2188624174, 0x1a34f3a824604c4434e1699a6690d4, 0x1a36f3a824604c44354481a0b24174,
  0x1402113a82470490335645c08b0c174, 0x14022f3a824610cd304cd0988d30494, 0x14024f3a82461161590d022e0458494, 0x14026f3a82462028685646910433614,
  0x14028f3a824640245856d591a60c174, 0x1402af3a82462201411212220b0c094, 0x1402cf3a82464024334d033426810d4, 0x1402ef3a824610cd5c17022e0458494,
  0x14030f3a824612046a4280c0c14c0d4, 0x14032f3a8246202868564691305b614, 0x14034f3a824611613417022e0458494, 0x14036f3a824611615916469a0458494,
  0x224c0089d4123170310c14c0280b493, 0x224c2f3a824606046a0286a20b23574, 0x224c4f3a824606046a5a9821a6684d4, 0x224c6f3a82461204826082416449174,
  0x224c8089d41230c1590c14c0280b493, 0x224cb13a824606060b504829a923494, 0x224ccf3a8246202d0c0d02242441174, 0x224cef3a824606046a029225a6684d4,
  0x224d0f3a824612048208924164434d4, 0x224d2f3a8246202d0c1646a0244b4d4, 0x224d4f3a824606046a5a8225a6684d4, 0x224d6f3a824606046a5a98248b684d4,
  0x2b3c0079d41230ca8050d484890b513, 0x2b3c2003cea091892412d4848880532, 0x2b3c4079d41230eb0b530436080b513, 0x2b3c6079d412310d2194d484890b513,
  0x2b3c8079d41230ca8050d4848880533, 0x2b3ca079d412310d224275b6080b513, 0x2b3cc003cea091892412d4360980532, 0x2b3ce003cea09189241014b60980532,
  0x2b3d0079d412310d224265048880533, 0x2b3d2003cea091892412d484890b512, 0x2b3d4079d41230ca805244b6080b513, 0x2b3d6003cea0918869110436080b512,
  0x41ec0f3a824605a8225a80ac8924034, 0x41ec2f3a82462026829a14120153614, 0x41ec4f3a824611a4340cd4b430334d4, 0x41ec6f3a8246208d820286920624174,
  0x41ec8f3a8246202b21c8d485a43b614, 0x41eca079d4123201699a44c08a804d3, 0x41eccf3a824605a8220288188924034, 0x41ecef3a824605a9821a80ac8924034,
  0x41ed0079d4123201699a4411a70b573, 0x41ed2079d41232016ac2d43427804d3, 0x41ed4079d41232016ac2d491a70b573, 0x41ed6f3a824605a9821a809a0824034,
  0x5e600079d4123201698282342d38513, 0x5e602079d4123090098290c0e123533, 0x5e604f3a824606045b54122c3053534, 0x5e606f3a824606043114d82da151114,
  0x5e608079d41230900ae082354123533, 0x5e60a079d41230900ae098114d81113, 0x5e60c079d412320169829811a454133, 0x5e60e079d41232016ae08686013c133,
  0x5e610f3a824605a80a1a9699a923494, 0x5e612f3a824605a80a488699a923494, 0x5e614f3a82460604436072203053534, 0x5e616079d4123090098288114d81113,
  0x73d00f3a82461da4820880b60724114, 0x73d02f3a8246182d21da60a9a480574, 0x73d04f3a824618262242d340c14c114, 0x73d06f3a82461e046a02d818270c174,
  0x73d08f3a824618262242d590d049134, 0x73d0af3a8246188d229ab229a468574, 0x73d0cf3a82461826222015b56d44114, 0x73d0ef3a82461da4826086848a69134,
  0x73d10f3a824620304352d485045c134, 0x73d12f3a82462030435014c10d34134, 0x73d14f3a824618262242d3417049134, 0x73d16f3a8246182622201310d049134,
  0x89600f3a824612015860882c245b4d4, 0x89602f3a824605a4821a45b57041174, 0x89604f3a824604c1336013110d090d4, 0x89606f3a824604c133601311246c174,
  0x89608f3a824621a4440cd82c8b24094, 0x8960b13a824604e16983058564484d4, 0x8960cf3a824612015860882c2431174, 0x8960ef3a824605705b6045c1046c174,
  0x89610f3a82461201586090adb059174, 0x89612f3a8246248d091304c09031114, 0x89614f3a824605a4821a4310cd4b4d4, 0x89616f3a824604c1336015b52d090d4,
  0x8f9a0f3a82460488824903b4c4804f4, 0x8f9a2f3a82460488821a43856169154, 0x8f9a4f3a824611a15c0ed0b52153534, 0x8f9a6079d412312d434ed2343030493,
  0x8f9a8f3a824604890a6015056169154, 0x8f9aa079d412312d490e16920458493, 0x8f9ac079d41231014b4ed2343030493, 0x8f9aef3a824611a15c150240c1540d4,
  0x8f9b0f3a824611a1304e4690d038574, 0x8f9b2079d4123101405416920458493, 0x8f9b4f3a824611a130541805043b534, 0x8f9b6f3a824611a1305418053039114,
  0x95ba0079d412313033544485a4685b3, 0x95ba2f3a82461c24585a46a60438514, 0x95ba4f3a824604890c02d4860a69d74, 0x95ba6079d41231304b541305a4685b3,
  0x95ba8079d4123104304f0405a4685b3, 0x95baa079d4123024486016a20450513, 0x95bac079d4123024440900a08d54133, 0x95bae079d4123024486016a4303c133,
  0x95bb0f3a82460488812014c08721954, 0x95bb2079d4123104484ed585a4685b3, 0x95bb4079d4123104440e1305a4685b3, 0x95bb6079d4123024440900a60450513,
  0x9faa0079d41230c4804f0490f033613, 0x9faa2079d41230c4804f0435415b613, 0x9faa4079d4123104584c12408d4c173, 0x9faa6079d41231016c1418052153513,
  0x9faa8079d412312d090f0241043b513, 0x9faaa079d41231016c0e46910d38533, 0x9faac079d41230c4804f05b54443613, 0x9faae079d4123104335612408d410d3,
  0x9fab0079d41230c4804f0310ed4b613, 0x9fab2079d412312d0914d0b50153513, 0x9fab4079d41231016c1418056d390d3, 0x9fab6079d41231016c0e4690c154173,
  0xae3a0079d412302b241014060759173, 0xae3a2003cea09181592096a48d49172, 0xae3a4003cea09181340286a48d434d2, 0xae3a6003cea09181340286a48d49172,
  0xae3a8079d4123026805243ada14b4d3, 0xae3aa079d41230268050d4342651173, 0xae3ac079d41230268050d32a0441173, 0xae3ae079d4123028534890a5a14b4d3,
  0xae3b0003cea09181340292260441172, 0xae3b2079d4123026804eb0a5a14b4d3, 0xae3b4003cea09181340292208d434d2, 0xae3b6003cea09181340286a1a14b4d2,
  0xca660079d412308d22c24690d038513, 0xca662079d412308d219b02417038513, 0xca664079d41230244b48669204540d3, 0xca666f3a824611a45848d21a0a21954,
  0xca668079d412308d219b0240c154133, 0xca66a079d41231043348a6982444113, 0xca66c079d41231305b48a6adb041133, 0xca66e079d4123104334878182449133,
  0xca670079d4123024405a60b48d38573, 0xca672079d4123104585aa099b041133, 0xca674079d4123024405ab805a13c0d3, 0xca676079d41231303120a22c2444113,
  0xd2780f3a82462e0782c8b0916430494, 0xd2782f3a8246182a2188b090d058494, 0xd2784f3a82461c280a088819a1804d4, 0xd2786f3a8246182a2188b0916430494,
  0xd2788f3a824629a4584c43060b69174, 0xd278af3a82461c280a6080988d0b574, 0xd278cf3a8246182a218866c17058494, 0xd278ef3a8246182a22da60916430494,
  0xd2790f3a82462888220286ac8d0b574, 0xd2792f3a8246182a22dab6c0c430494, 0xd2794f3a82461c296a4286ac8d0b574, 0xd2796f3a82461827098266c0c430494,
  0xf7120079d4123104691ab219b05c113, 0xf7122079d41230f00c1016ac8a240d3, 0xf7124079d41230f00c12d22e0a80573, 0xf7126079d41230f00c12d21827240d3,
  0xf7128f3a824610d04354469a06684d4, 0xf712a079d412313024086099b031133, 0xf712c079d41231303050d8202d23573, 0xf712e079d4123104691a682db05c113,
  0xf7130079d41231043412d8202d23573, 0xf7132079d41231043410122201684d3, 0xf7134079d41231045912122201684d3, 0xf7136079d41230f00c10169a0a80573,
  0x110a00003cea0918982490540d00b4f2, 0x110a02003cea09189821a45116d24152, 0x110a04003cea09188225a4385700b4f2, 0x110a06003cea09189824903b4cd24152,
  0x110a08079d41231043ae01505700b4f3, 0x110a0a003cea091882202d3c0d00b4f2, 0x110a0c079d41231014860a6a43023613, 0x110a0e003cea09188225a45116d24152,
  0x110a10079d41231044b4884b4cd24153, 0x110a12079d4123101440872203023613, 0x110a14003cea091882202d534cd24152, 0x110a16079d4123104405a65916d24153,
  0x1156c0079d412310d22e044409033513, 0x1156c2079d41230245b4276ae0768533, 0x1156c4079d4123024311a722c2723513, 0x1156c6079d412310d22e04486015b513,
  0x1156c8f3a8246048621c876a1aa68534, 0x1156ca079d4123024311aa09a0768533, 0x1156cc079d4123024311a7219aa68533, 0x1156ce079d412310d21830406015b513,
  0x1156d0f3a82460486234e4584cb68534, 0x1156d2079d41230245b4276982723513, 0x1156d4079d412316481c2b811a13c133, 0x1156d6f3a82460486234cb6ae0768534,
  0x11bea0003cea0918981830311a149112, 0x11bea2003cea0918982e04334304b532, 0x11bea4079d4123101440e14914d21db3, 0x11bea6079d41230ca0ac30311a143533,
  0x11bea8003cea0918981830311a143532, 0x11beaa003cea0918822c8d5c08d41112, 0x11beac079d41230ed098266ada824113, 0x11beae003cea0918821a04334304b532,
  0x11beb0079d41231013054d590f00a9b3, 0x11beb2079d4123104429a1591a143533, 0x11beb4079d41230ca0ac30311a149113, 0x11beb6079d41230ca099a13408d41113,
  0x1377a0003cea091896a02d540c1690f2, 0x1377a2003cea091880a42d540c1690f2, 0x1377a4003cea091880a20138561690f2, 0x1377a6003cea091896a02d3b4c480552,
  0x1377a8079d4123101329a450561690f3, 0x1377aa079d41231013ac90534c480553, 0x1377ac003cea091880a42d3b4c480552, 0x1377ae003cea091880a2015116480552,
  0x1377b0079d4123101440284b4c480553, 0x1377b2079d4123101329a43916480553, 0x1377b4003cea091896a5a450561690f2, 0x1377b6079d4123101440265c0c1690f3,
  0x139c60f3a824605a43050d0b48a240d4, 0x139c62f3a824605a45c12d0b48a240d4, 0x139c64f3a824610c15856d4c124690f4, 0x139c66f3a824605a45c16d2289023514,
  0x139c68f3a824605a4304cd2282d23514, 0x139c6af3a824605a45c0c16aa0168534, 0x139c6cf3a824610c1334d04b52180554, 0x139c6ef3a824610c1584c448504690f4,
  0x139c70f3a824605a45c101805a780574, 0x139c72f3a824605a430524685a769174, 0x139c74f3a824610c13356448504690f4, 0x139c76f3a824605a4305616aa0168534
]

def mhkebpFirstRepairs : List CosetSolutionWord :=
  mhkebpFirstRepairRecords.map (decodePackedCosetRepairWord 3173)

theorem mhkebpFirstRepairs_checked :
    mhkebpFirstRepairs.all (CosetSolutionWord.check depthSixMHKEBPUndo 20) = true := by
  decide +kernel

def mhkebpFirstRepairLanes : Fin 24 → Nat :=
  cosetRepairLaneFast (mhkebpFirstRepairs.map CosetSolutionWord.position) 3173

private theorem mhkebpFirstRepairLanes_sound :
    RawCosetLaneSound depthSixMHKEBPPosition 20 3173 mhkebpFirstRepairLanes := by
  intro g hc marked
  unfold mhkebpFirstRepairLanes at marked
  rw [cosetRepairLaneFast_eq] at marked
  apply cosetRepairLane_sound _ g hc marked
  simpa only [CosetSolutionWord.rows, List.map_map, Function.comp_def] using
    CosetSolutionWord.rows_sound depthSixMHKEBPUndo_correct mhkebpFirstRepairs_checked (3173 : Fin 40320)

theorem mhkebpFirstRow_checked :
    checkCosetMaskedCover (fun j => (mhkebpFirstGeometry j).cornerImage)
      (fun j => (mhkebpFirstGeometry j).edgeRoute) (fun j => (mhkebpFirstGeometry j).middlePull)
      mhkebpFirstPrior 3173 mhkebpFirstRepairLanes mhkebpFirstRowSources 38 = true := by
  decide +kernel

theorem depthSixMHKEBP_row3173 : CosetRowSound depthSixMHKEBPPosition 20 3173 physicalBits :=
  checkCosetMaskedCover_sound
    (fun j => CosetEntryGeometry.entry_checked (mhkebpFirstGeometry_checked j))
    mhkebpFirstFit
    (fun j => CosetEntryGeometry.corner_correct (mhkebpFirstGeometry_checked j))
    (fun j => CosetEntryGeometry.edgeRoute_valid (mhkebpFirstGeometry_checked j))
    (fun j => CosetEntryGeometry.middlePull_correct (mhkebpFirstGeometry_checked j))
    mhkebpFirstPrior_sound mhkebpFirstRepairLanes_sound mhkebpFirstRow_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
