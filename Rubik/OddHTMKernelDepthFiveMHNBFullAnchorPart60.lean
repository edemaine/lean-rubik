module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch60 : List Nat := [
  0x1fc1675035f1f, 0xb4a2fbc015f23, 0xb3a2fbd815f25, 0x3c7af96805f2d, 0x8a7af97005f2e,
  0xe9a2f79015f35, 0xdaa2f7b815f36, 0x397af9d805f3b, 0x6d7af9f005f3e, 0xd242f69815f42,
  0xdf72fa3805f47, 0xa581544035f49, 0xdbfafa5005f4a, 0xec52f6f815f4c, 0xe472fa7805f4f,
  0xe252fa8005f50, 0x989afa9005f52, 0xbf52fab805f57, 0x450af58815f58, 0xd872faf805f5f,
  0x460af62815f68, 0xc152fb6005f6c, 0xa152f8a815f70, 0x81e2fb8805f71, 0xb4a2fbc005f78,
  0xb3a2fbd805f7b, 0xe8a2fc0805f81, 0xbe52fc2005f84, 0xa1b2f8f015f86, 0x1fc1675025f87,
  0x34b2f7d015f89, 0xa222fc5005f8a, 0x929af7c815f8c, 0x544af83015f8f, 0xdb0afc9005f92,
  0xb60af87015f96, 0xb6a2fcc005f98, 0x999afcd005f9a, 0x54e2fcd805f9b, 0x130afd2805fa5,
  0x1e79c9c025fa6, 0x120afd3805fa7, 0x1b1277e815fad, 0x140afd8005fb0, 0xaf2781015fb2,
  0x150afda005fb4, 0x11eafda805fb5, 0xa3afdc005fb8, 0xb3afde005fbc, 0x3ada76d815fc1,
  0x3bda76e815fc3, 0x4b6afe3005fc6, 0x4a6afe3805fc7, 0x2c61cc5825fca, 0x31da777815fcb,
  0x91bafe8805fd1, 0x972fea005fd4, 0x273afec005fd8, 0x9c3afec805fd9, 0x82bafef005fde,
  0x48a768815fe1, 0x2d3aff1805fe3, 0x6859432835fe6, 0x2a62ff4805fe9, 0xee51cab825feb,
  0x2e278a015ff0, 0x7e1278c815ff2, 0x303aff9805ff3, 0x1ae2ffa005ff4, 0x8c6affb805ff7,
  0x7d12789015ff9, 0x89baffe005ffc, 0x2c3affe805ffd, 0x863afff005ffe, 0x935a791016003,
  0x756b002806005, 0x2e3b004006008, 0x416300680600d, 0x746b00700600e, 0x253b009806013,
  0xc3b00b006016, 0x45ca82d01601a, 0x925a82d81601b, 0x92f3011006022, 0x7912831816023,
  0x3ab2832016024, 0x8e12833816027, 0x7612834016028, 0x456301500602a, 0xa40b01780602f,
  0x34da823816031, 0xb953019806033, 0x977301b006036, 0x7c5948e836039, 0x44da82201603a,
  0x1f61c8602603c, 0x5a6301e80603d, 0xbb6b01f00603e, 0xae61c88826041, 0x381282b816043,
  0xba6b022806045, 0x9173024006048, 0x2df302700604e, 0x66fa819816053, 0xcb5302b806057,
  0xdf5302e00605c, 0xafa302e80605d, 0x811283a816064, 0xa423032806065, 0xdc43033006066,
  0xdd6b034806069, 0x206303600606c, 0x541283c81606d, 0xbca303a806075, 0xde5303b806077,
  0x2a12846016078, 0x4c6303c806079, 0xad43040006080, 0x945a84d816083, 0xcc6b043806087,
  0x955a84a016088, 0x965a84a816089, 0xbb5304600608c, 0x2af284701608e, 0x3bfb048806091,
  0x2e927f1816093, 0x1d7b04b006096, 0x1f79d14026098]

theorem mhnbFullAnchorBatch60_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch60 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch60_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch60) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch60_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
