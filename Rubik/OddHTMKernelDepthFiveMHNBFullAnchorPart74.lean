module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch74 : List Nat := [
  0xc973a8700750e, 0x6159ded817510, 0x1fd9e7d837511, 0xf083a89007512, 0x6359df2817513,
  0x5143a8d00751a, 0xd34ba8f80751f, 0x86a3ac8827521, 0x2ca3aca827522, 0x5059eb3037524,
  0x4e59dfb017527, 0xde1dfa017528, 0x2529df901752a, 0xc873a9780752f, 0x1a7ba99007532,
  0x2afba9a007534, 0x1ffba63027538, 0x3891e94817539, 0x2bfba9d80753b, 0x20fba9f00753e,
  0x3859e9781753f, 0x60fbaa1807543, 0x5efbaa2007544, 0x3491e9b017546, 0x4559e87017548,
  0xd823aa780754f, 0x4659e8c817558, 0xc13baae00755c, 0x8923ab0807561, 0x1dd9e79817563,
  0xcf3bab4007568, 0xa1bbab500756a, 0x1fd9e7d81756b, 0x6e1e7e01756c, 0x7ca3a8082756f,
  0x1ed9e80817571, 0xa4bbabb007576, 0xdec3abb807577, 0x30a3abe80757d, 0xdcc3abf00757e,
  0x2f59ea4017583, 0x3059ea0817585, 0xddc3ac3807587, 0x2e59ea1017589, 0xd23bac680758d,
  0x86a3ac8807591, 0x8cc3ac9807593, 0x2ca3aca807595, 0x5059eb3017596, 0xe43bacc807599,
  0x9fbbacd00759a, 0x5159eb001759c, 0xce3bad28075a5, 0xbc3bad38075a7, 0x370bade8275a9,
  0x37fbadc8275ae, 0x350bad78075af, 0x360badc0075b8, 0x37fbadc8075b9, 0x370bade8075bd,
  0xedbbae18075c3, 0xed4bae28075c5, 0x89f3ae30075c6, 0xe023ae40075c8, 0x4459ec20175ca,
  0xf0f3ae60075cc, 0x4359ec78175cd, 0xae0bb098275cf, 0xec4baeb8075d7, 0x1cd9eb60175dc,
  0x892baef0075de, 0xecbbaf08075e1, 0x1ad9eb90175e2, 0xaefbaf38075e7, 0x5f59ed98375ed,
  0x5f59ed98175f1, 0xaefbaf38275fb, 0xf02bafe0075fc, 0xe0c3aff0075fe, 0x5e59edd017601,
  0xaffbb03807607, 0x541ee401760c, 0xadfbb08007610, 0xaf0bb08807611, 0xae0bb09807613,
  0x2c59eec817615, 0xad0bb0b007616, 0x1191eea817619, 0x2b59ee981761b, 0x2a59ee701761e,
  0x3924399817623, 0x39bc39a817625, 0x62bc39c017628, 0x68bb1500762a, 0x70bb1680762d,
  0x60bb1b007636, 0x1663b1c807639, 0xa8008502763a, 0x54bc39081763b, 0x1bbbb21007642,
  0x263b22007644, 0x1a64392017646, 0x23bc394817648, 0x24bbb24807649, 0xa63b2500764a,
  0x1abc39501764e, 0x3f93b2d80765b, 0xf6c38781765f, 0x100c38a017664, 0x33bc3a8017674,
  0x346c3a7817677, 0x2cd091683767b, 0x28643ad81767d, 0x316bb3f80767f, 0x1e5091a837681,
  0x45bbb43807687, 0x63bc3ba817688, 0x21643b6017690, 0x28bc3b6817691, 0xae3b49007692,
  0x58bbb4a007694, 0x1b3bb4b007696, 0xa0004902769a, 0x542444e81769d, 0x9313b4f00769e,
  0x7313b518076a3, 0x1363b528076a5, 0x7513b548076a9]

theorem mhnbFullAnchorBatch74_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch74 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch74_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch74) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch74_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
