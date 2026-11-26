module

public import Rubik.OddHTMKernelFiveTurnAxialData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def fiveTurnAxialExtensionRows28 : List (List (Fin 18) × Nat) := [
  ([0, 13, 8, 2], 0x2e3017170b8b05c542e2817130b89007e02e24171130fc1dc442e20170f0b87007dc03ec00310),
  ([0, 13, 8, 3], 0x2e3e01f90b8f8451783f2b145ab8f05c742e38171b0b8d05c64006201fb00fd05c382e0a16f60),
  ([0, 13, 8, 4], 0x2e4c01fa0b930595c43ca36561b9285c902e4617220b9085c8003f2003100fd85c3c2e0c16f70),
  ([0, 13, 8, 5], 0x2e6417310b9805cbc2e5c172d0b9605cac2e5417290b9405c9c03f401f9001885c402cd476f80),
  ([0, 13, 8, 12], 0x2e8217400b9f800c403fc01fd0b9f05cf42e78173b0b9d05ce42e7017370b9b05cd42e6817330),
  ([0, 13, 8, 13], 0x2e9417490ba4007f0006201fe0ba385d182e8b77450ba205d0c2e8401fd0ba105a7c43da36a01),
  ([0, 13, 8, 14], 0x2eac17550baa007f403f800310ba985d482ea203b5e1da70167aea0174f0ba705d342e98174b0),
  ([0, 13, 8, 15], 0x620201010005d502e90173f0bb105d842ec0175f0baf05d742eb8175b0bad05d642eb017570),
  ([0, 13, 8, 16], 0x3fe0031010085d542e9217400bb405d9c2ecc17650bb205d8c04000200010005b1843e036c71),
  ([0, 13, 8, 17], 0x40001ff001885d582e9417410bba05dcc2ee417710bb805dbc2edc176d0bb605dac2ed417690),
  ([0, 13, 16, 6], 0x2f0417810bc005dfc2efc177d0bbe05dec0b66a03201015880c2ef417790bbc05ddc2eec17750),
  ([0, 13, 16, 7], 0x2f0b77845bc1dde142f0817830bbd8af642ef7a20200190080ad7ab2b2415eaaaf4e56480bd35)
]

theorem fiveTurnAxialExtensionRows28_checked : fiveTurnAxialExtensionRows28.all checkFiveTurnAxialExtensionRow = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
