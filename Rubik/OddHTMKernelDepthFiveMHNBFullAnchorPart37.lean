module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch37 : List Nat := [
  0x3309d56003aac, 0x32f9d56803aad, 0xf151d59003ab2, 0x6e594ed013ab4, 0xb141d5c803ab9,
  0xe441d5d803abb, 0x4f6312c823abc, 0xeeb9d5f803abf, 0x2461d61003ac2, 0xb249d63803ac7,
  0x27f311d023ac9, 0x5641d65003aca, 0xe519d67803acf, 0x65894e0013ad0, 0xacf9d6c003ad8,
  0x4b29d6d003ada, 0x78f1d6f003ade, 0x1199d70803ae1, 0x5fc1502813ae4, 0x5dc1d72803ae5,
  0xc699d74003ae8, 0x3761d76803aed, 0xbec1d77003aee, 0xe753109023af1, 0x611150a813af3,
  0xd021d7b003af6, 0x1ec1d7d003afa, 0x6821d7e003afc, 0x75f1d7f003afe, 0x9fc1d7f803aff,
  0x8bda8b7033b01, 0x61d9513813b06, 0xd61512013b08, 0x2829511013b0a, 0x4a61d85803b0b,
  0xee49d86803b0d, 0x586b9c0813b11, 0x15bb9c3013b16, 0x596b9c3813b17, 0x5a6b9c5813b1b,
  0x5b6b9c8013b20, 0x5d6b9c8813b21, 0x10bb9c9013b22, 0x5c6b9ca813b25, 0x3b59d95803b2b,
  0x3a59d96803b2d, 0xe7eba2d033b2e, 0x17bb9b6013b32, 0x623b9bb013b34, 0x6cbb9bb813b35,
  0x5e3b9be013b3d, 0x3959d9f803b3f, 0x5f39aa013b44, 0x3159da4803b49, 0x2cfba28833b4a,
  0x3459e1b823b4f, 0x110b9b0813b51, 0xe74ba38833b59, 0xa29e03023b5e, 0x7c3b9d4013b63,
  0x823b9d0013b64, 0x1e59e0a823b6d, 0x39e9db7803b6f, 0xa11e30023b71, 0x8739d8013b74,
  0x3be9dbc003b78, 0x31e9dbc803b79, 0x2c73a55033b7d, 0x3ae9dbf003b7e, 0x7f6b9dd813b83,
  0xe739db013b86, 0x7aa3a76813b8d, 0xc50ba78013b90, 0x1461dca803b95, 0x2159dcf003b9e,
  0x4059dd2003ba4, 0x3e59dd3803ba7, 0xf23ba69813ba9, 0x4159dd5003baa, 0x3f49dd7003bae,
  0xa963a70813bb0, 0xfe1dd9803bb3, 0x1c7ba5c013bb8, 0x44fba5c813bb9, 0x1a7ba99033bbe,
  0x3259de1803bc3, 0x1ffba63013bc6, 0x43fba63813bc7, 0x3291de4803bc9, 0x3491e9b023bcb,
  0x3359de6003bcc, 0x28a9de7003bce, 0x82a3a81013bd0, 0x7ca3a80813bd3, 0x1ed9e80823bd5,
  0xc973a87013bd6, 0x1fd9e7d823bda, 0x6159ded803bdb, 0x1161dee803bdd, 0xb5fba83813bdf,
  0x6259df2003be4, 0x6359df2803be5, 0x5143a8d013beb, 0x4c59df7803bef, 0x2529df9003bf2,
  0xde1dfa003bf4, 0x4e59dfb003bf6, 0x5059eb3023bf8, 0x2ca3aca833bfa, 0x86a3ac8833bfc,
  0x4d59dff803bff, 0xe74ba38813c01, 0xa29e03003c06, 0x7c3b9d4033c0b, 0x661e06003c0c,
  0x1e59e0a803c15, 0xda4ba43813c17, 0x7c9e0c003c18, 0x1391e0c803c19, 0xe7eba2d013c20,
  0x2959e11803c23, 0xb4fba32813c27, 0xb663a34013c29, 0xdaeba36813c2c, 0x2859e17003c2e,
  0x3391e1a803c35, 0x3459e1b803c37, 0x2871e1d003c3a]

theorem mhnbFullAnchorBatch37_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch37 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch37_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch37) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch37_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
