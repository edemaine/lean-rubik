module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairModel
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def depthSixAHNHNARepairRow2 : List Nat := [0x14852069da70412d3851009c8b0b4f4, 0x22ece06a9aa1350169c8d440e1590f4, 0x5cacc069da7040c181e0821da60c0f4, 0x1055ae60350d30028805044b50481c34]

theorem depthSixAHNHNARepairRow2_checked :
    checkAHNHNARepairRow 2 depthSixAHNHNARepairRow2 = true := by
  decide +kernel

def depthSixAHNHNARepairRow4 : List Nat := [0xcf6e254954348e043350d4b50158614, 0xda59460350d301500c1044342432e14]

theorem depthSixAHNHNARepairRow4_checked :
    checkAHNHNARepairRow 4 depthSixAHNHNARepairRow4 = true := by
  decide +kernel

def depthSixAHNHNARepairRow7 : List Nat := [0x7190a069da70120b819b04354482db4]

theorem depthSixAHNHNARepairRow7_checked :
    checkAHNHNARepairRow 7 depthSixAHNHNARepairRow7 = true := by
  decide +kernel

def depthSixAHNHNARepairRow8 : List Nat := [0x4b844069da7018272350d8056482e14, 0x610ca069da702e014c029699a4504f4]

theorem depthSixAHNHNARepairRow8_checked :
    checkAHNHNARepairRow 8 depthSixAHNHNARepairRow8 = true := by
  decide +kernel

def depthSixAHNHNARepairRow9 : List Nat := [0xc194c60350d30a01510d0584d022e14, 0xc195460350d30a01384cd340c469a14, 0xe924a54954348c27804c43410482834]

theorem depthSixAHNHNARepairRow9_checked :
    checkAHNHNARepairRow 9 depthSixAHNHNARepairRow9 = true := by
  decide +kernel

def depthSixAHNHNARepairRow18 : List Nat := [0x9be8069e0a1a206820892182922214, 0x2100e5540ed141015060681c2b0a894, 0x210165540ed14101391ab0b4ed310f4, 0xa25680301a8698045b430434d00a153, 0xc9e885534f0020290ac88819a981894, 0xe66e05534f0134c4385a60c0f0404f4, 0xe66e25534f0134c4385a909dab09c34, 0xf586e06a9aa034d03c08669c280c0f4, 0x12057000180d434c024027699aa0b532, 0x1256665534f0140d009c8669c890b554, 0x1256765534f0140d009c866a829240f4, 0x138b0c06aa071b4c15b50d5c0cd4c0d4]

theorem depthSixAHNHNARepairRow18_checked :
    checkAHNHNARepairRow 18 depthSixAHNHNARepairRow18 = true := by
  decide +kernel

def depthSixAHNHNARepairRow48 : List Nat := [0xfdaa06aa071988a0b4cd5342969154, 0xfdae55354d284d021c2b81c28810f4, 0x598525534f011a078110d3c02654154, 0x6b61260350d3003031208091303c134, 0xdb5c655354d199a76c02621e06829b4, 0xdb5ca55354d199a76c02881141434f4, 0xdb5d055354d1a1b009e098288b69db4, 0xdb5d455354d199a76c028810e444154, 0xdf4765534f01208d391a6240f05b4f4, 0xf564460350d30141234ed310ca24094, 0x127ed406a9aa010c469e0b69c28804f4]

theorem depthSixAHNHNARepairRow48_checked :
    checkAHNHNARepairRow 48 depthSixAHNHNARepairRow48 = true := by
  decide +kernel

def depthSixAHNHNARepairRow50 : List Nat := [0xbe208069da70194d491448189040614, 0xe83b4069da702028228303048d440f4, 0xea2c20034ed38110586070920869833, 0xea2c80034ed38121485aa69a0121833, 0x1038e206a9aa02029811a43c0c481894]

theorem depthSixAHNHNARepairRow50_checked :
    checkAHNHNARepairRow 50 depthSixAHNHNARepairRow50 = true := by
  decide +kernel

def depthSixAHNHNARepairRow59 : List Nat := [0x1d3a8069e0a1ac28804e1411a16a214]

theorem depthSixAHNHNARepairRow59_checked :
    checkAHNHNARepairRow 59 depthSixAHNHNARepairRow59 = true := by
  decide +kernel

def depthSixAHNHNARepairRow66 : List Nat := [0x1522406a9aa028300a209810e1340d4, 0x1b820069da7011614c10d0a20868574]

theorem depthSixAHNHNARepairRow66_checked :
    checkAHNHNARepairRow 66 depthSixAHNHNARepairRow66 = true := by
  decide +kernel

def depthSixAHNHNARepairRow68 : List Nat := [0xeb920301a86980d09a086854d34113, 0xa3fc85534f0121a13c0888282982834, 0xa3fd05534f0121aa684c1391ab69c34, 0xb51845534f0121a7691703c08b69c94, 0xe2be8069da7119a72182a6988d81db4, 0x12fa645540ed0242b240c433521590d4]

theorem depthSixAHNHNARepairRow68_checked :
    checkAHNHNARepairRow 68 depthSixAHNHNARepairRow68 = true := by
  decide +kernel

def depthSixAHNHNARepairRow72 : List Nat := [0x122a25540ed019a7099a7099a453494, 0x122b65540ed0182a2350482a0809e14, 0x1cff258b82f615613c0300ae0780574, 0x4098e069e0a18561391a681c8969c94, 0x69ad05540ed0260a690c4505a881c34, 0x850d05534f001a0a805013920b82834, 0xb868e02aa07680c43c1700a88981c93, 0xb869602aa07681103910169da86a893, 0xba5a25540ed02090505a881c8821e14, 0xba5b45540ed020903920869c280aa14, 0x10020e06a9aa110cd3b42681c8881c94]

theorem depthSixAHNHNARepairRow72_checked :
    checkAHNHNARepairRow 72 depthSixAHNHNARepairRow72 = true := by
  decide +kernel

def depthSixAHNHNARepairRow96 : List Nat := [0xbf75006a9aa1356d3402b240d05c154]

theorem depthSixAHNHNARepairRow96_checked :
    checkAHNHNARepairRow 96 depthSixAHNHNARepairRow96 = true := by
  decide +kernel

def depthSixAHNHNARepairRow114 : List Nat := [0x1301e2069da7036066c029819a431214]

theorem depthSixAHNHNARepairRow114_checked :
    checkAHNHNARepairRow 114 depthSixAHNHNARepairRow114 = true := by
  decide +kernel

def depthSixAHNHNARepairRow126 : List Nat := [0x1979406a9aa01887685a45b5643b534]

theorem depthSixAHNHNARepairRow126_checked :
    checkAHNHNARepairRow 126 depthSixAHNHNARepairRow126 = true := by
  decide +kernel

def depthSixAHNHNARepairRow131 : List Nat := [0x6ea26069da7004865114d4111009a14]

theorem depthSixAHNHNARepairRow131_checked :
    checkAHNHNARepairRow 131 depthSixAHNHNARepairRow131 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
