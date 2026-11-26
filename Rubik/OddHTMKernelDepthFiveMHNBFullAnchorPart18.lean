module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch18 : List Nat := [
  0x89e8e32001c64, 0x88bc94e811c69, 0x87bc94f811c6c, 0x8768e38801c71, 0x5748e3b001c76,
  0x8868e3c801c79, 0x423c945811c7b, 0x8668e3f001c7e, 0xc74937011c80, 0x6e6c935811c85,
  0x6f6c92e811c87, 0x4f38e44001c88, 0x6e18e46801c8d, 0x4e38e48001c90, 0x6d6c930011c94,
  0x1970e4b001c96, 0xddd49f6811c9b, 0xaa00b90821c9d, 0x9af49f1011c9e, 0x81a8e51001ca2,
  0x6718e52001ca4, 0x9f88e56801cad, 0xe14c9ee811caf, 0x5bf0e5a001cb4, 0xdd64a0f811cbb,
  0xf224a0a811cbe, 0xa9d8e5f801cbf, 0x3018e61801cc3, 0xa2c8e64801cc9, 0x3530e65001cca,
  0x9a7c9d9811ccf, 0xd300e6c001cd8, 0xc8b8e6c801cd9, 0x59a8e6d001cda, 0xd6bca02011ce0,
  0xd400e72801ce5, 0x87c8e74001ce8, 0x8798e76801ced, 0xd500e78001cf0, 0xd600e7a001cf4,
  0xd468e7b001cf6, 0x8c2c9eb011cf8, 0x7228e7e001cfc, 0xb840e80801d01, 0x9bac71f031d03,
  0xd488e83001d06, 0x8d98e85801d0b, 0xd700e86001d0c, 0x62f4a6d011d10, 0x74f8e8a801d15,
  0x6c74a69011d16, 0x8108e8b801d17, 0x8308e8e801d1d, 0x70f8e90001d20, 0x8208e92001d24,
  0x7f78e92801d25, 0xcd0ca81811d29, 0x6928e96001d2c, 0xdb3c750031d2d, 0x2bc8e98001d30,
  0xce0ca86811d31, 0x43e4a82811d36, 0xccf8e9c801d39, 0x2b18e9d801d3b, 0x7d74a7c011d3e,
  0xa048ea0801d41, 0xadc8ea1801d43, 0x348c743831d46, 0x5a7ca50811d48, 0x7c0ca50011d49,
  0x7174a4f011d4a, 0x1f30ea6001d4c, 0x4330ea7001d4e, 0x7b0ca53011d51, 0x7d0ca4c811d53,
  0xae30eaa801d55, 0x42e4a79011d5a, 0xc428ead801d5b, 0xd140eb1001d62, 0x8430eb2001d64,
  0x6018eb5001d6a, 0xcbd8eb7801d6f, 0x63f4a63011d70, 0xc534a62011d73, 0x7a70ebd001d7a,
  0x6be476a031d7b, 0xc734a60811d7f, 0x8e98ec1801d83, 0xc9d8ec2001d84, 0xb348ec3801d87,
  0x71f8ec6001d8c, 0x72f8ec6801d8d, 0xec8c978811d90, 0xed8c978011d91, 0x96f8eca801d95,
  0x19b0ecb001d96, 0x9878ecd801d9b, 0x57a8ecf001d9e, 0x1728ed0001da0, 0x7c48c1e021da2,
  0x7ca8ed2001da4, 0xa128ed3801da7, 0x7cc46b2031da9, 0x5af0ed5001daa, 0x6dc8ed6001dac,
  0x7c1c992011daf, 0xb56c993011db0, 0xb46c98d811db4, 0x6d9c6b6031db7, 0x1248edc001db8,
  0xa18c960811dc0, 0xcda8ee1801dc3, 0x792c6a3031dc8, 0xb300c05821dc9, 0xd800ee6001dcc,
  0x55a8ee7001dce, 0x8a30ee8001dd0, 0xda6c988811dd6, 0xcbf8eed801ddb, 0xd900eef801ddf,
  0x8a64980011de4, 0xda00ef2801de5, 0xa230ef5001dea, 0xc96c972011deb, 0x34a0c25021dee,
  0xc04c96a811def, 0x54f0ef9001df2, 0xc76c96f811df4]

theorem mhnbFullAnchorBatch18_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch18 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch18_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch18) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch18_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
