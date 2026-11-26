module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch16 : List Nat := [
  0x8098c99801933, 0x27c4682811939, 0x20c0c9d00193a, 0xe100f6502193f, 0xa740ca0001940,
  0xacd8ca4001948, 0x8b9c9c5031949, 0x3928ca500194a, 0x912c68301194e, 0x456cab8811955,
  0x466cac2811958, 0x2168cae80195d, 0x1470cb3001966, 0x1dc8cb500196a, 0x76e8cb680196d,
  0x173ca9601196e, 0x81e8cb780196f, 0x7cbca9c011976, 0x3e3ca9a811978, 0x17f4a9701197a,
  0x4a38cbe80197d, 0x574a8a011980, 0x2440cc1801983, 0x4f0cc2001984, 0x9b7cb07031987,
  0x78e8cc4801989, 0x77e8cc580198b, 0xf8ca8f81198e, 0x7438cc9801993, 0x4b38cca001994,
  0x393caad811998, 0x83c0ccd80199b, 0x5138cd10019a2, 0x4118cd58019ab, 0x82e8cd60019ac,
  0x8a3caaf0119af, 0x3a3caa08119b1, 0x1b40cd90019b2, 0x1ff0d520219b3, 0x18b8cdb0019b6,
  0x5038cdb8019b7, 0x6b3caa40119b8, 0xae40d548219ba, 0x7038ce00019c0, 0x7fb8ce08019c1,
  0xb74aa90119c2, 0x7738ce28019c5, 0x40ce40019c8, 0x79a4be68119c9, 0x79b0da80219ce,
  0xca0cbeb0119d7, 0x5a2cbe90119da, 0xc200cee0019dc, 0x7360cf08019e1, 0x3ef4bc90119e4,
  0xa9c8cf48019e9, 0x7c74bc30119f2, 0xcd74bc48119f5, 0x73a0cfc8019f9, 0x4444bb50119fb,
  0x7740cfe8019fd, 0x32c8d00001a00, 0x3228d01001a02, 0x267cbbc011a04, 0x730cbba811a09,
  0x710cbb7011a0e, 0xaba8d07801a0f, 0x7040d0a001a14, 0x61c0d0a801a15, 0xb3e4bdf811a16,
  0xa928d0c801a19, 0xbe14be2011a1d, 0xb4e4be3011a1e, 0x1f98d11001a22, 0x6118d11801a23,
  0x76a4bcc811a29, 0x1f40d15001a2a, 0x7098d1a001a34, 0xc7e4bd4811a39, 0x7798d1d801a3b,
  0xab48d1f801a3f, 0x6c8d20001a40, 0xe9e4b31011a43, 0x5170d25001a4a, 0x2e18d29801a53,
  0xdae4b34811a54, 0x8a3caaf031a57, 0x7cbca9c031a5a, 0x2f70d2e001a5c, 0x29c8d30001a60,
  0xa840d30801a61, 0xb5e4b14011a66, 0x76e8cb6821a69, 0x2918d35801a6b, 0x5574b11011a6e,
  0xa0a8d38801a71, 0x3330d39001a72, 0xc300d3a801a75, 0xfa8d3b001a76, 0xc400d3e801a7d,
  0x9b7cb07011a7f, 0x958cb06011a80, 0x5774b05011a82, 0xb270d42801a85, 0xc500d46801a8d,
  0x7ab0d48001a90, 0x8060d4a801a95, 0xc600d4f001a9e, 0x1bf0d50001aa0, 0x1ff0d52001aa4,
  0xc9e4b1a811aa5, 0x5370d53001aa6, 0x18b8cdb021aa7, 0xae40d54801aa9, 0xb374b1d811aab,
  0x7f18d56801aad, 0x7738ce2821ab0, 0xc0d4b22011ab4, 0xabd0d5a801ab5, 0x9520d5c801ab9,
  0x3ac8d5d001aba, 0x7640d5e801abd, 0xba8d5f001abe, 0x9ea8d5f801abf, 0x34f4afd011ac2,
  0xa314afa011ac8, 0x542caf9011aca, 0xb66caf8011acd]

theorem mhnbFullAnchorBatch16_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch16 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch16_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch16) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch16_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
