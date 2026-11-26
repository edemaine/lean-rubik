module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch49 : List Nat := [
  0xf1f26b2804d65, 0xcf1a6b3804d67, 0x1a2b195014d6a, 0x86db1a1834d6c, 0x2cdb196814d6d,
  0xd71a6b7804d6f, 0x6e13185014d74, 0xf1426be004d7c, 0xcfba6bf004d7e, 0xedaa6c1804d83,
  0x895b18a014d85, 0x97f26c7004d8e, 0xbbea6c8004d90, 0xb1626cc804d99, 0x5e2a6cd004d9a,
  0x2aab17f014d9e, 0x5ea26d2004da4, 0x714319a014da5, 0x22b18c034da6, 0x7b131a0014dab,
  0xed226d6804dad, 0xd7ba6d7004dae, 0xf1f26b2824daf, 0xf22a6d9804db3, 0xe0ba6da004db4,
  0x86db1a1814db5, 0xe01a6db004db6, 0xe5c26df824db8, 0x37a26dd804dbb, 0xe5c26df804dbf,
  0x372a6e1004dc2, 0x8e5b1ab814dc6, 0xe5726e6024dc8, 0x8e931a9814dcb, 0xe5726e6004dcc,
  0x159a6e8804dd1, 0x5fdb242814dd5, 0x45db243014dd6, 0x43db245814ddb, 0x5f13211834ddd,
  0xbbf26ef804ddf, 0x5ddb248814de1, 0xe7f26f2004de4, 0xc53a6f2804de5, 0xe9d26f5004dea,
  0x8a13234814def, 0x6d13236814df3, 0x391323b014df4, 0x3c626fd004dfa, 0xdaf26ff804dff,
  0x27a2701004e02, 0x9ca2701804e03, 0xdff2703804e07, 0x671322d014e0a, 0x87b22e014e0c,
  0x6513230014e10, 0xaf3a70b804e17, 0x2ea270e004e1c, 0x711324e014e1d, 0x7d4b252014e20,
  0x6ddb1f9834e21, 0x3862712804e25, 0xadea717004e2e, 0x7cdb201834e2f, 0x1142718804e31,
  0xb13a71c804e39, 0xb9f271f004e3e, 0x5f4321d834e41, 0x2b1325d814e43, 0xbac2723804e47,
  0x8693291834e4b, 0x57db27e814e4d, 0x42db280014e50, 0x272a729004e52, 0x339a72a804e55,
  0x60db283014e56, 0x4b6272d804e5b, 0x4bf272f004e5e, 0x8b5b274014e62, 0xe5d2731804e63,
  0xdf42733804e67, 0x9c2a735004e6a, 0x5662736004e6c, 0x8893278814e70, 0xbf4a73b804e77,
  0x852a73c004e78, 0x840b269814e83, 0x845b26b814e87, 0x850b26e014e8c, 0x5713289814e91,
  0x56a274a004e94, 0x8b9328f014e96, 0xaf9a74c804e99, 0x601328c014e9c, 0xec22750804ea1,
  0x8693291814ea5, 0xbfc2753804ea7, 0x5743295814eaa, 0x875b29f814eaf, 0x885b29e814eb0,
  0xac0a75c004eb8, 0x865b29a814eb9, 0x319a75d004eba, 0x782a75f004ebe, 0x91bafe8814ec1,
  0x972fea014ec4, 0x273afec014ec8, 0x38a764804ec9, 0x82bafef014ece, 0x48a768804ed1,
  0x78a769804ed3, 0x6859432824ed6, 0x3ada76d804edb, 0x3bda76e804edd, 0xa3afdc014ede,
  0xb3afde014ee2, 0x4b6afe3014ee4, 0x4a6afe3814ee5, 0x2c61cc5834eee, 0x31da777804eef,
  0x130afd2814ef5, 0x1e79c9c034ef6, 0x459277b804ef7, 0x1b1277e804efd, 0x140afd8014f00,
  0xaf2781004f02, 0x5892782004f04, 0x11eafda814f05]

theorem mhnbFullAnchorBatch49_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch49 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch49_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch49) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch49_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
