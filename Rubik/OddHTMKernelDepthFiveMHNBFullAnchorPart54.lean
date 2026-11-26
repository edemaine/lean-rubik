module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch54 : List Nat := [
  0xb152a88805511, 0x2b7ae33815516, 0xb9a2a8d80551b, 0x5f29a8103551d, 0xbaaaa8f80551f,
  0x67b2a90005520, 0xd442a93805527, 0x5d4aa9700552e, 0xac52a98005530, 0x5c1aa99805533,
  0xeaa2a9a005534, 0xa511a9a035539, 0xa022a9d00553a, 0x732aa9e00553c, 0xada2aa0005540,
  0xcde2e48815541, 0x77616f5825545, 0xc452aa3005546, 0x77f16f7025548, 0x24f2aa500554a,
  0x7862aa580554b, 0x2bf2e4f01554e, 0xa64aaaa805555, 0x2fcaaac005558, 0x70e2aae80555d,
  0xa97adaf81555e, 0x2f1aab1805563, 0x8172dab015566, 0x1f4aab500556a, 0x70aaab600556c,
  0x76b177f02556e, 0xab42ab8805571, 0x77aaab9005572, 0xc7f178682557d, 0x142aac0005580,
  0x7621788825581, 0x790ad83815587, 0x297ad82815588, 0xccaaac580558b, 0xc6a2aca005594,
  0x4aaaacb005596, 0x65b2acc005598, 0x4ee2acc805599, 0x772179582559b, 0xa552ace00559c,
  0x77b17980255a0, 0xcc42ad18055a3, 0x434aad30055a6, 0xcda2da78155a7, 0xa061a6d0355a9,
  0x2bb2da00155ab, 0xd112da10155ac, 0x51cad910155b2, 0xcaa2adb8055b7, 0x8362ae10055c2,
  0xa3a2ae58055cb, 0xa32aae78055cf, 0x26f2ae90055d2, 0x69b2aeb0055d6, 0x50299c50355d8,
  0xb8a2d718155db, 0xa5a973d8255dc, 0xb3199bb8355e1, 0xb6caaf18055e3, 0x46caaf40055e8,
  0x132ad480155ea, 0x6bb2af60055ec, 0x79cad4f0155ed, 0x7aaad4d0155f6, 0xc7617628255f7,
  0x18caafc0055f8, 0x19caaff0055fe, 0x18a9998035608, 0xb2a2b0680560d, 0x76c9993035611,
  0xb652b0b805617, 0xa7e2d68015618, 0x6db2b0e00561c, 0xa4e2d69815620, 0xaa19757825622,
  0xe2a2b13005626, 0xe4bab13805627, 0x95aab14005628, 0x9e22b1500562a, 0x76f1767025634,
  0x96aab1d00563a, 0xaea2d5e81563d, 0xc7b176e82563f, 0x5b4ab2700564e, 0x5b1ab29805653,
  0xd5a2b2b805657, 0x6762b2c005658, 0xd352b2e80565d, 0xa5e197c03565e, 0xc842b31805663,
  0x4de2b32805665, 0xabf2b33805667, 0xe5f2b3600566c, 0xe63ab3680566d, 0x3e32b39005672,
  0xd4f2b3b805677, 0x237adfa815678, 0x97adf6015680, 0xaa52b40805681, 0x9ef2b41005682,
  0x9f3ab43005686, 0x4ce2b44805689, 0x504ab4500568a, 0x72b2b4700568e, 0xa5c968d825697,
  0xc8eab4c805699, 0x3d1ab4d00569a, 0xab3ab4e80569d, 0x8162b508056a1, 0x8132e0b0156a6,
  0xa93ae0d8156ab, 0xa952b578056af, 0xa8f2b588056b1, 0xa9a2b5a8056b5, 0xd311a3a8356ba,
  0xa322b5e8056bd, 0x87f2def0156be, 0xa5417b00256bf, 0x6962b628056c5, 0xa5a2b640056c8,
  0x23f2de90156ca, 0xaca2b668056cd, 0x7b2ab6a0056d4]

theorem mhnbFullAnchorBatch54_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch54 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch54_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch54) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch54_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
