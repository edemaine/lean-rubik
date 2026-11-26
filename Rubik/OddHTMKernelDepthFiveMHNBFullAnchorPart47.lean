module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch47 : List Nat := [
  0x5eb38d6014a23, 0x86eb701034a24, 0xf1e2513004a26, 0xb8d38c8814a2c, 0xb9d2516804a2d,
  0x9832517004a2e, 0xb7ea518804a31, 0xeceb8cf814a34, 0xedeb8cf014a35, 0xb2ea51e804a3d,
  0xbfea51f804a3f, 0xe7ca520804a41, 0x2732521004a42, 0xf1ca522004a44, 0x17338bb014a47,
  0x2332524004a48, 0xb092524804a49, 0xbe72528004a50, 0x897b8c2014a51, 0x8b7b8be814a52,
  0x9afb8bf814a56, 0xc52a52d804a5b, 0xc642531004a62, 0x464a533004a66, 0x471a535804a6b,
  0x62b38dd014a71, 0xe962539004a72, 0xe82b8e3814a76, 0x6c338e3014a77, 0xc072540004a80,
  0xda7a540804a81, 0x981a541004a82, 0xa8d2542804a85, 0x9d42544004a88, 0x6d43896014a8b,
  0xe9c2547804a8f, 0xf162549004a92, 0x6d4a136024a96, 0xbc6b89e814a98, 0xf17254d804a9b,
  0xbd6b89c814a9c, 0x99b388b014aa1, 0xaa5a12c824aa4, 0x9c32554004aa8, 0x9a4a557004aae,
  0xe8ba558804ab1, 0x9ab388f014ab3, 0xf34255b004ab6, 0x47a255e804abd, 0x943255f004abe,
  0x794a560004ac0, 0xb35a11f824ac1, 0xc12a562804ac5, 0xa1eb887814ac6, 0xbeea565804acb,
  0x9b42568804ad1, 0x7e32569004ad2, 0x8842569804ad3, 0xdbc38b7014ad7, 0xb47b8b5814ad8,
  0xdf938b6014ada, 0x6b3256e004adc, 0xdb238b1014add, 0xe672570804ae1, 0xf192571004ae2,
  0xbe1a573004ae6, 0x43a38a2814aeb, 0x7d338a0014aed, 0xcd6b8a7814aee, 0xedb2579004af2,
  0xce6b8aa814af4, 0xed7a57a804af5, 0xcdd257e804afd, 0xdb7a57f004afe, 0xb77a57f804aff,
  0x6ac2582004b04, 0x8bc3985014b05, 0x914a583004b06, 0xf30b989014b09, 0x279a586804b0d,
  0xdac398f814b0e, 0x621a589804b13, 0xe2fb98c014b15, 0x901a58c004b18, 0xead258e804b1d,
  0xd62a58f804b1f, 0x9cca590004b20, 0x9c9a592804b25, 0xd693982014b28, 0xeaba597004b2e,
  0x9c42599804b33, 0xdf2a59b804b37, 0xe5ba59d004b3a, 0x563259e004b3c, 0x88fb976814b40,
  0x8b0b972814b42, 0xbf1a5a3804b47, 0x39c25a5004b4a, 0x8a2399c014b4b, 0x8a73810034b52,
  0x669a5aa004b54, 0xda0b9a4814b5a, 0xd90b9a3814b5f, 0x8823991814b60, 0x42a3991014b61,
  0xcb9a5b5804b6b, 0xcb3399b814b6f, 0xecb25b8804b71, 0xeb225ba004b74, 0x89c3948814b78,
  0x151a5bc804b79, 0xd82b94b814b7e, 0xcf9a5c1804b83, 0xe7bb951014b85, 0xc9c25c3804b87,
  0xe7625c6004b8c, 0xc5925c6804b8d, 0x59e25c8804b91, 0xdd23940814b94, 0xf26393e814b98,
  0xdd725cc804b99, 0xf2325d3004ba6, 0x89a25d4804ba9, 0x440b932014bab, 0x430b935814bb0,
  0xedd25d9004bb2, 0xae5a1a3824bb3, 0xf0a25da004bb4]

theorem mhnbFullAnchorBatch47_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch47 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch47_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch47) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch47_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
