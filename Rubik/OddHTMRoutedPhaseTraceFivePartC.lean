module

public import Rubik.OddHTMRoutedPhaseTraceFour
public import Rubik.OddHTMRoutedPhaseSparse

/-! Check a batch of saved corner rows at radius 5. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def fifthRows16 : List RecordedRow := [
  ⟨13656, decodePositions 8 0xb84ad70772c853d8c6b3bf4e77720ee889db6b, [4, 5]⟩,
  ⟨13663, decodePositions 5 0x524b39fa903f6201c5981148, [2, 3, 7]⟩,
  ⟨13672, decodePositions 8 0xd7d3dafa23555de79839abe73578a691dca103, [2, 7]⟩,
  ⟨13676, decodePositions 6 0x2926b51efc68cf847cf01c6b032fc, [2, 3, 4, 5]⟩,
  ⟨13680, decodePositions 6 0x1f8bf3eb2a425827ee3405280007a, [0, 2, 4, 5, 8]⟩,
  ⟨13700, (2 ^ 170253) ||| (2 ^ 452493), [3, 5]⟩,
  ⟨13708, decodePositions 8 0xa4c8f497aa8da7cf6764c30e984a92b47a31b6, [2, 3]⟩,
  ⟨13713, decodePositions 16 0xe9b1dd3633a68c716acb879d70f32ba8657468a76b8fad31f56c3b46c7391ce723109141d91c, [0, 1, 2, 4, 5, 7, 8]⟩,
  ⟨13718, (2 ^ 112927) ||| (2 ^ 173407) ||| (2 ^ 265553) ||| (2 ^ 446993), [3, 6]⟩,
  ⟨13723, (2 ^ 108593) ||| (2 ^ 169073) ||| (2 ^ 274063) ||| (2 ^ 455503), [3, 6]⟩,
  ⟨13729, (2 ^ 177802) ||| (2 ^ 278602), [9]⟩,
  ⟨13745, (2 ^ 343560) ||| (2 ^ 359242) ||| (2 ^ 464520) ||| (2 ^ 467615), [8, 9]⟩,
  ⟨13750, (2 ^ 211118) ||| (2 ^ 264745), [2, 7]⟩,
  ⟨13786, (2 ^ 385730) ||| (2 ^ 459518), [2, 7]⟩,
  ⟨13818, (2 ^ 168960) ||| (2 ^ 274155) ||| (2 ^ 330240) ||| (2 ^ 334635), [3, 6]⟩,
  ⟨13845, decodePositions 5 0x5fa66a1c4d3b372004e2281c, [4, 5]⟩,
  ⟨13862, (2 ^ 246064) ||| (2 ^ 258315) ||| (2 ^ 351246) ||| (2 ^ 359115), [8, 9]⟩,
  ⟨13867, (2 ^ 109326) ||| (2 ^ 452046), [8]⟩,
  ⟨13895, (2 ^ 63195) ||| (2 ^ 264795) ||| (2 ^ 325275) ||| (2 ^ 332178), [2, 7]⟩,
  ⟨13897, decodePositions 10 0x362e6eb60bd60abac14f5826c0a81464028a23509369e3a5, [0, 4, 7, 8]⟩,
  ⟨13904, decodePositions 16 0xe9bdbd3797a690742f5e2e29c14561788bec067d752f49695b4aa67d54ad226e444204a82f51, [0, 2, 3, 4, 6, 8]⟩,
  ⟨13913, decodePositions 9 0x6cfa5af54b5d6cebad8d75ad801525170444388500d, [0, 2, 3, 5, 8]⟩,
  ⟨13918, decodePositions 6 0x29618d1bb54cee295bd4201882fb5, [2, 4, 8, 9]⟩,
  ⟨13928, decodePositions 11 0x1d34739a73716f8a588146b81f5b13dfe22f67c23bf8202002ee0, [2, 3, 6, 8]⟩,
  ⟨13942, decodePositions 14 0x2961f50da6891730e89e1d0f434a782825022c6032bc033252f4c99df924731ab66, [0, 1, 3, 4, 8, 9]⟩,
  ⟨13944, (2 ^ 133743) ||| (2 ^ 135850) ||| (2 ^ 254703) ||| (2 ^ 256833), [0, 1]⟩,
  ⟨13960, (2 ^ 349923) ||| (2 ^ 357706) ||| (2 ^ 470883) ||| (2 ^ 478547), [0, 1]⟩,
  ⟨13968, (2 ^ 141241) ||| (2 ^ 152152) ||| (2 ^ 161401) ||| (2 ^ 454552), [4, 5]⟩,
  ⟨13979, decodePositions 16 0xe0995b3e9b09676122ea6faf496b276744400a815ccd3839a6b72678a4c3a4959181cf700b26, [0, 1, 2, 4, 5, 7, 8, 9]⟩,
  ⟨13983, decodePositions 9 0x57552ad38c8c80114472122c3b2d05189805600014e, [3, 4, 6]⟩,
  ⟨13988, (2 ^ 109672) ||| (2 ^ 141193) ||| (2 ^ 149992) ||| (2 ^ 262153), [4, 5]⟩,
  ⟨14001, (2 ^ 298338), [2]⟩,
  ⟨14011, (2 ^ 168914) ||| (2 ^ 274105) ||| (2 ^ 330194) ||| (2 ^ 334585), [3, 6]⟩,
  ⟨14032, (2 ^ 112850) ||| (2 ^ 325904) ||| (2 ^ 334610) ||| (2 ^ 446864), [3, 6]⟩,
  ⟨14052, decodePositions 10 0x2bd5fd755bae9dd5d329f87fbeb9b464208a0d80568000f6, [2, 4, 5, 7, 8]⟩,
  ⟨14063, decodePositions 6 0x3752f29bde49a3c8c83812ef00ace, [2, 3, 4, 7]⟩,
  ⟨14101, (2 ^ 113002) ||| (2 ^ 326046) ||| (2 ^ 334762) ||| (2 ^ 447006), [3, 6]⟩,
  ⟨14109, (2 ^ 141391) ||| (2 ^ 150008), [4]⟩,
  ⟨14114, decodePositions 7 0x14b0fe77dcc3fff7e15ef7f84ae2093f1d, [8, 9]⟩,
  ⟨14119, decodePositions 14 0x379e857567aeac95d29aa2cd52c97a36a11015d5b4ba12303b3086e440204b82f50, [2, 4, 5, 7, 8, 9]⟩,
  ⟨14128, decodePositions 19 0x1c12bf0977612e7a4d5d496c276824892e9124f0ffbe17bb34e2e69c4ead8bd30932321a393de6e5d89377126e7, [0, 1, 2, 3, 6, 8, 9]⟩,
  ⟨14130, decodePositions 8 0xe69cbc5be772e0d2bafa1a82c13fd79b8ab5af, [8, 9]⟩,
  ⟨14147, (2 ^ 71528) ||| (2 ^ 141416) ||| (2 ^ 152168) ||| (2 ^ 454568), [4, 5]⟩,
  ⟨14174, decodePositions 8 0xde7c14af021fc03f0c27d7b4bfb5d7f45ae397, [0, 3, 6, 8, 9]⟩,
  ⟨14179, decodePositions 6 0x12b4f246173eeac7dbbc474007e20, [4, 8, 9]⟩,
  ⟨14184, (2 ^ 133743) ||| (2 ^ 136414) ||| (2 ^ 254703) ||| (2 ^ 258265), [8, 9]⟩,
  ⟨14199, decodePositions 6 0x3778b516969dab6c536d28eb2289b, [4, 5]⟩,
  ⟨14204, decodePositions 6 0x372a052bd9a19806aa001fec820c0, [8, 9]⟩,
  ⟨14233, decodePositions 10 0x2bd53575b2aeb5d5a8a91933a2827424ce78cfc0593800e7, [2, 3, 6, 8]⟩,
  ⟨14240, (2 ^ 143887) ||| (2 ^ 157191) ||| (2 ^ 164047) ||| (2 ^ 459591), [2, 7]⟩,
  ⟨14249, decodePositions 18 0x382336c5cfc2665847ce92d9cf6bf9da9f0fe9a0087b4e7269a669cc5d3393262324c45c9875c1ff303af2, [0, 1, 2, 4, 5, 7, 8, 9]⟩,
  ⟨14254, (2 ^ 110391) ||| (2 ^ 143743) ||| (2 ^ 150711) ||| (2 ^ 264703), [2, 7]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows16_checked : fifthRows16.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows16_sound : ∀ c, RowSound 5 c (savedLayer fifthRows16 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows16_checked

def fifthRows17 : List RecordedRow := [
  ⟨14261, decodePositions 5 0x52bf29de350fec95af903ff2, [8, 9]⟩,
  ⟨14269, (2 ^ 131373) ||| (2 ^ 138719) ||| (2 ^ 464474) ||| (2 ^ 474093), [8, 9]⟩,
  ⟨14311, decodePositions 6 0x205002666e46300650001f9700a40, [2, 3, 4, 7]⟩,
  ⟨14320, decodePositions 12 0xea4ddd3763a6e574cf4af4c15d562ba69d74749ec7d3b1a118bf227a8, [0, 2, 4, 5, 7, 8]⟩,
  ⟨14340, decodePositions 7 0x1a0edf41a857a52ad31ca0fd92b0823536, [3, 4, 8, 9]⟩,
  ⟨14351, decodePositions 10 0x3a70c74dbee9a09c84db79a743f522f5205d4501fc902ece, [0, 3, 6, 8, 9]⟩,
  ⟨14352, decodePositions 11 0x1d36c7a6b474d14e7d7b3d88a7624212f1407fa13c28051100048, [0, 2, 4, 5, 7]⟩,
  ⟨14372, (2 ^ 100874) ||| (2 ^ 262154), [3, 5]⟩,
  ⟨14380, decodePositions 14 0x386bcefee7dfcc7be59f66b8ecb17d8fe5b1fc295d84f01f56b6099bc115af9c970, [0, 1, 3, 4, 8, 9]⟩,
  ⟨14385, decodePositions 10 0x3a723f347fa575d46ac9f5823eafc7bf60239c01fd702eb2, [2, 3, 6, 8]⟩,
  ⟨14429, (2 ^ 215034) ||| (2 ^ 275829), [4, 5]⟩,
  ⟨14430, (2 ^ 177454) ||| (2 ^ 278254), [9]⟩,
  ⟨14445, (2 ^ 356040) ||| (2 ^ 358894) ||| (2 ^ 477000) ||| (2 ^ 479968), [8, 9]⟩,
  ⟨14449, (2 ^ 295738) ||| (2 ^ 396538), [2, 4]⟩,
  ⟨14454, (2 ^ 296806) ||| (2 ^ 397606), [3, 7]⟩,
  ⟨14465, decodePositions 8 0xb05e75bdeab7af53e0875772eaea9d539b6588, [4, 5]⟩,
  ⟨14469, decodePositions 8 0xae74d5beeeb76456de672e76e5921b8afb6ff6, [2, 7]⟩,
  ⟨14485, (2 ^ 73235) ||| (2 ^ 215057) ||| (2 ^ 294995) ||| (2 ^ 396497), [3, 6]⟩,
  ⟨14492, decodePositions 6 0x29048cf99190622a0e452de8a34d1, [2, 7]⟩,
  ⟨14505, decodePositions 8 0xe9533d2023a3a474693742c4e7665cb8439648, [0, 1, 8, 9]⟩,
  ⟨14528, decodePositions 8 0x9b51b369de6a95cd0fb741fae78b1cbb139751, [0, 1, 8, 9]⟩,
  ⟨14542, (2 ^ 85180) ||| (2 ^ 94002) ||| (2 ^ 470711) ||| (2 ^ 477947), [0, 1]⟩,
  ⟨14558, decodePositions 8 0xb05735e3e2b80056fb89a87334a02691c4c9a3, [0, 1, 8, 9]⟩,
  ⟨14649, decodePositions 8 0x7df10fb9f5f738bec8874190e7721cb6e39685, [0, 1, 8, 9]⟩,
  ⟨14695, (2 ^ 13498) ||| (2 ^ 154618) ||| (2 ^ 155230), [0, 1]⟩,
  ⟨14704, (2 ^ 235258) ||| (2 ^ 240814), [0, 1]⟩,
  ⟨14706, (2 ^ 295576) ||| (2 ^ 326134) ||| (2 ^ 335896) ||| (2 ^ 456856), [2, 7]⟩,
  ⟨14715, (2 ^ 172312) ||| (2 ^ 275612) ||| (2 ^ 333592) ||| (2 ^ 336092), [3, 6]⟩,
  ⟨14728, (2 ^ 74385) ||| (2 ^ 215132) ||| (2 ^ 336092) ||| (2 ^ 336465), [4, 5]⟩,
  ⟨14738, decodePositions 8 0x9a14533d0e6351cc66572d2ce5961c734b8cc8, [3, 6]⟩,
  ⟨14747, decodePositions 8 0xdf2dd4d3d69577d20e7a2dbb20db9a9312b4e2, [0, 1, 2, 4, 8, 9]⟩,
  ⟨14751, (2 ^ 434627) ||| (2 ^ 437505) ||| (2 ^ 443233) ||| (2 ^ 443248), [0, 8, 9]⟩,
  ⟨14754, decodePositions 6 0x2900c51e037d146f8c04b78a96dec, [0, 1, 2]⟩,
  ⟨14765, (2 ^ 235309) ||| (2 ^ 237859) ||| (2 ^ 364209) ||| (2 ^ 365225), [8, 9]⟩,
  ⟨14773, decodePositions 8 0xb064b5e4f6b806d6fd5139a227240434907b51, [0, 1, 8, 9]⟩,
  ⟨14811, decodePositions 8 0x72db8e5999b4ecb65a03c03276f80ed7d9da47, [4, 5]⟩,
  ⟨14818, decodePositions 6 0x30760d2281a404d214041b4083426, [2, 3, 4, 5]⟩,
  ⟨14822, decodePositions 8 0xb07395bfaeb7dc5485e9abd7349ae691c4a4b3, [2, 7]⟩,
  ⟨14827, (2 ^ 63966) ||| (2 ^ 205086), [2, 4]⟩,
  ⟨14834, (2 ^ 162233) ||| (2 ^ 202553) ||| (2 ^ 323513) ||| (2 ^ 336164), [4, 5]⟩,
  ⟨14844, decodePositions 8 0xd5b53ab687081556fe3adfc320e912f9525c64, [0, 1]⟩,
  ⟨14855, (2 ^ 47254) ||| (2 ^ 54634) ||| (2 ^ 226352) ||| (2 ^ 235364), [0, 1]⟩,
  ⟨14866, (2 ^ 111933) ||| (2 ^ 333693) ||| (2 ^ 335910) ||| (2 ^ 456870), [3, 6]⟩,
  ⟨14879, (2 ^ 215150), [7]⟩,
  ⟨14904, (2 ^ 153729) ||| (2 ^ 154781) ||| (2 ^ 215261) ||| (2 ^ 294849), [3, 6]⟩,
  ⟨14926, (2 ^ 325904) ||| (2 ^ 336221) ||| (2 ^ 386384), [2, 7]⟩,
  ⟨14939, (2 ^ 114428) ||| (2 ^ 154748) ||| (2 ^ 154810) ||| (2 ^ 215228), [4, 5]⟩,
  ⟨14940, (2 ^ 333608) ||| (2 ^ 336188), [3]⟩,
  ⟨14956, (2 ^ 122146) ||| (2 ^ 123207) ||| (2 ^ 356366) ||| (2 ^ 358718), [8, 9]⟩,
  ⟨14961, decodePositions 8 0xdf39cad1f8bcc21797c2e0a85c1301f3f0354e, [8, 9]⟩,
  ⟨14967, (2 ^ 154766) ||| (2 ^ 155531) ||| (2 ^ 215246) ||| (2 ^ 457931), [2, 7]⟩,
  ⟨14976, decodePositions 6 0x1cbc1392a241ec28370904711d8dd, [0, 1]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows17_checked : fifthRows17.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows17_sound : ∀ c, RowSound 5 c (savedLayer fifthRows17 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows17_checked

def fifthRows18 : List RecordedRow := [
  ⟨14981, (2 ^ 74114) ||| (2 ^ 202394) ||| (2 ^ 323354) ||| (2 ^ 336194), [4, 5]⟩,
  ⟨14996, (2 ^ 74529) ||| (2 ^ 397089), [0]⟩,
  ⟨15028, decodePositions 12 0xa4775480cdada4b526f6a2f2d3e7da754b4861689c6c68bd2f7d25b73, [0, 1, 2, 8, 9]⟩,
  ⟨15033, (2 ^ 375884) ||| (2 ^ 377146) ||| (2 ^ 378394) ||| (2 ^ 378454), [0, 1, 8, 9]⟩,
  ⟨15036, decodePositions 8 0xb05b95bceab78a5655643b9e876fd09f120a09, [3, 6]⟩,
  ⟨15047, decodePositions 8 0x905f4cf858c18a179282dee8596601a3d02a96, [2, 3, 4, 8, 9]⟩,
  ⟨15064, decodePositions 8 0xb04f75e55eb7bd56f2a7617cec29dd4fdba0d7, [0, 1, 8, 9]⟩,
  ⟨15080, (2 ^ 114182) ||| (2 ^ 456902), [8]⟩,
  ⟨15086, (2 ^ 75142) ||| (2 ^ 214982) ||| (2 ^ 335942) ||| (2 ^ 337222), [2, 7]⟩,
  ⟨15094, (2 ^ 186587) ||| (2 ^ 197511) ||| (2 ^ 356102) ||| (2 ^ 358791), [8, 9]⟩,
  ⟨15100, (2 ^ 202655) ||| (2 ^ 323615) ||| (2 ^ 456883), [4, 5]⟩,
  ⟨15115, (2 ^ 153791) ||| (2 ^ 154731) ||| (2 ^ 215211) ||| (2 ^ 294911), [3, 6]⟩,
  ⟨15138, decodePositions 17 0x7202793d56f3a41b1d5ada175a34e8f27d1e4c2342f468508a2cd1457a28ad45158562400ec881d89, [0, 3, 6, 8, 9]⟩,
  ⟨15235, (2 ^ 10373) ||| (2 ^ 68088) ||| (2 ^ 211973), [4, 5]⟩,
  ⟨15238, (2 ^ 7596) ||| (2 ^ 11933) ||| (2 ^ 173213) ||| (2 ^ 269676), [3, 6]⟩,
  ⟨15253, decodePositions 6 0x1fb3dbd9b379f6cf3c19d3ddb8af3, [8, 9]⟩,
  ⟨15262, (2 ^ 370470) ||| (2 ^ 370478), [8, 9]⟩,
  ⟨15278, decodePositions 7 0x99c1122d72184a40fb66a0b836c606d34, [2, 6, 8, 9]⟩,
  ⟨15283, decodePositions 8 0xdc5e907a31e7e93cf2660908b69dd6903ac6c8, [0, 3, 6, 8, 9]⟩,
  ⟨15332, (2 ^ 148910) ||| (2 ^ 150257) ||| (2 ^ 169070) ||| (2 ^ 390830), [2, 7]⟩,
  ⟨15339, decodePositions 16 0xd8d2b142560f10a781548b428a554ed919db0d3b53076a04d41090aa10db321b540369506d0f, [0, 1, 3, 6, 8, 9]⟩,
  ⟨15346, (2 ^ 222293) ||| (2 ^ 240605) ||| (2 ^ 370657) ||| (2 ^ 379477), [0, 1]⟩,
  ⟨15384, (2 ^ 7644) ||| (2 ^ 10084) ||| (2 ^ 211684) ||| (2 ^ 269724), [4, 5]⟩,
  ⟨15430, (2 ^ 390925) ||| (2 ^ 452536), [2, 7]⟩,
  ⟨15434, decodePositions 56 0xd15c5a2b6ed3a65a744b4e156599aac4655884976192ec125d654aa2683def07bba0ec7c1d8d83b170762a0ec4c1d8583aa70752a0657c0ca6818d50059a0003bfffe6ef30ddd89bbadb63ac51984a330145ad28b5851646a2c85458fa8b1e5163aa2c65415627fde4ffb89dea13bb72776c3db447b66c596c0b2a21653627bb0364606c84, [0, 1, 3, 6, 8, 9]⟩,
  ⟨15450, (2 ^ 191679) ||| (2 ^ 196815) ||| (2 ^ 252159) ||| (2 ^ 257295), [2, 4, 5, 7]⟩,
  ⟨15471, (2 ^ 177773) ||| (2 ^ 269738) ||| (2 ^ 330218) ||| (2 ^ 339053), [3, 6]⟩,
  ⟨15493, (2 ^ 177819) ||| (2 ^ 269880) ||| (2 ^ 330360) ||| (2 ^ 339099), [3, 6]⟩,
  ⟨15499, (2 ^ 291531) ||| (2 ^ 331851) ||| (2 ^ 390840), [2, 7]⟩,
  ⟨15511, decodePositions 12 0xdc6556a0a6d4085a7b8b2e951b4a9bc56378956f072d93f594f69a02d, [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨15520, decodePositions 8 0x7fc9afdce9ec06bcfaa61940c25c16d96ad82d, [3, 6]⟩,
  ⟨15531, decodePositions 15 0x1b1c960f28a78a53b67a76ca0ed589da93350a242b4436b486d5a0da401b37c0f48802a5, [0, 1, 3, 6, 8, 9]⟩,
  ⟨15538, (2 ^ 222437) ||| (2 ^ 234305) ||| (2 ^ 370705) ||| (2 ^ 377305), [0, 1]⟩,
  ⟨15567, (2 ^ 7838) ||| (2 ^ 12232) ||| (2 ^ 173512) ||| (2 ^ 269918), [3, 6]⟩,
  ⟨15577, (2 ^ 121433) ||| (2 ^ 122690) ||| (2 ^ 243650) ||| (2 ^ 249589), [0, 1]⟩,
  ⟨15597, (2 ^ 27997) ||| (2 ^ 30532) ||| (2 ^ 182081) ||| (2 ^ 191812), [0, 1]⟩,
  ⟨15625, (2 ^ 290150) ||| (2 ^ 390950), [3, 5]⟩,
  ⟨15630, decodePositions 8 0xb9b6b71516d3f5da76a4396a86f250dc621445, [2, 7]⟩,
  ⟨15641, decodePositions 8 0x715eadfed1bfc8377400eeea1b69836c1063c0, [4, 5]⟩,
  ⟨15645, decodePositions 6 0x2883ed09ea66ffa442f4123e81dea, [2, 3, 4, 7]⟩,
  ⟨15686, decodePositions 6 0x10c21a07e20db281b4b017ae01ece, [4, 8, 9]⟩,
  ⟨15691, decodePositions 8 0x79f0cf3dc97a0e2dad75a4ceb1ca14a361a894, [0, 3, 6, 8, 9]⟩,
  ⟨15703, decodePositions 8 0x7eb2afb4c9eb76bcfda62348c0b516d7ead6f5, [3, 6]⟩,
  ⟨15712, decodePositions 10 0x2f73eda859b509169f82cbbd3787c6f0d2de015b26690b1a, [0, 1, 2, 4, 8, 9]⟩,
  ⟨15770, decodePositions 52 0xe67abcc3279378f2025d271da4e2f49c2e9384bec1b7d82efae7df5c9bdab3794aef292d3c6da78d94f1a69e33c1d85802d2f4655e744bc4b177bcaca375946cb202d62a5ac54ad8a78b14ed5b432b410563caac62d5278a9dea4ed169da2c3b4527689cd3c298b692a0b251a049eea93c6d0d91c1b22c364286c84, [0, 1, 3, 6, 8, 9]⟩,
  ⟨15775, (2 ^ 112781) ||| (2 ^ 173261) ||| (2 ^ 269869) ||| (2 ^ 451309), [3, 6]⟩,
  ⟨15784, (2 ^ 117077) ||| (2 ^ 177557) ||| (2 ^ 269965) ||| (2 ^ 451405), [3, 6]⟩,
  ⟨15805, (2 ^ 7742) ||| (2 ^ 10145) ||| (2 ^ 110945) ||| (2 ^ 211745), [4, 5]⟩,
  ⟨15840, decodePositions 26 0x34a5d694b8d2961566c1d881a311b44efe8892d0c33a098b40fce7e2dcfc3d9f8573f0967bc0cf6199ec303b6a676d40ec4013b030db741b6e004ed8003f, [0, 2, 3, 4, 5, 7, 8]⟩,
  ⟨15851, (2 ^ 143931) ||| (2 ^ 158463), [3]⟩,
  ⟨15855, (2 ^ 143979) ||| (2 ^ 160623), [3]⟩,
  ⟨15860, (2 ^ 330711) ||| (2 ^ 330807) ||| (2 ^ 334695) ||| (2 ^ 338919), [2, 3]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows18_checked : fifthRows18.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows18_sound : ∀ c, RowSound 5 c (savedLayer fifthRows18 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows18_checked

def fifthRows19 : List RecordedRow := [
  ⟨15868, (2 ^ 73060), [0]⟩,
  ⟨15873, decodePositions 6 0x1cea9b626742c6884e4d04d21d8a7, [0, 1]⟩,
  ⟨15878, (2 ^ 157444) ||| (2 ^ 161261) ||| (2 ^ 278404) ||| (2 ^ 298564), [2, 7]⟩,
  ⟨15917, (2 ^ 62957) ||| (2 ^ 143597) ||| (2 ^ 157457) ||| (2 ^ 445997), [2, 7]⟩,
  ⟨15948, (2 ^ 274253), [2]⟩,
  ⟨15959, decodePositions 10 0x184d5ae5175c81eb13cd339aa56cc43ad6762cc1ffa82f8c, [0, 2, 4, 5, 7]⟩,
  ⟨15969, (2 ^ 234899) ||| (2 ^ 237556), [8, 9]⟩,
  ⟨15983, (2 ^ 311723) ||| (2 ^ 311932), [8, 9]⟩,
  ⟨15989, (2 ^ 112971) ||| (2 ^ 145865) ||| (2 ^ 153291) ||| (2 ^ 266825), [4, 5]⟩,
  ⟨15990, decodePositions 10 0x2ad7d55a96ab4a5569393364255ab40e4e78bdc1fc402e6b, [3, 5, 6, 8]⟩,
  ⟨15997, (2 ^ 153339) ||| (2 ^ 158825) ||| (2 ^ 178985) ||| (2 ^ 455739), [4, 5]⟩,
  ⟨16005, decodePositions 15 0x1c0f33725d5f7cebb1c146a9e1f8641ffa6661cc508123bd246d247d808f980101d01f8e, [0, 1, 2, 4, 7, 8, 9]⟩,
  ⟨16012, (2 ^ 217816) ||| (2 ^ 445853), [2, 7]⟩,
  ⟨16022, (2 ^ 143764) ||| (2 ^ 160719) ||| (2 ^ 221199) ||| (2 ^ 284884), [3, 6]⟩,
  ⟨16042, (2 ^ 77919) ||| (2 ^ 143777) ||| (2 ^ 158559) ||| (2 ^ 385697), [3, 6]⟩,
  ⟨16057, decodePositions 10 0x34ae0e9589d2ac3a556518e2a27eb4111e78c0c0542800ab, [0, 3, 6]⟩,
  ⟨16073, decodePositions 8 0xc42cb13cb60036abf254e06a948752206a4065, [0, 1, 2, 4, 8, 9]⟩,
  ⟨16114, (2 ^ 143656) ||| (2 ^ 158655) ||| (2 ^ 204136) ||| (2 ^ 299775), [3, 6]⟩,
  ⟨16116, (2 ^ 159077) ||| (2 ^ 179237) ||| (2 ^ 294244), [4, 5]⟩,
  ⟨16128, (2 ^ 132999) ||| (2 ^ 137415) ||| (2 ^ 354759) ||| (2 ^ 359175), [2, 4, 5, 7]⟩,
  ⟨16139, decodePositions 7 0xc50b110f0208543c608766f08e28000ac, [0, 1]⟩,
  ⟨16143, decodePositions 8 0xc434113ef110d2208903c728764b024b00013c, [0, 1]⟩,
  ⟨16148, decodePositions 11 0xf40d1e81623e003c53076210ad1a15a2c0b1b013b100f9900040, [0, 6, 8]⟩,
  ⟨16156, decodePositions 6 0x28d78cff9d4ac628eb74dc588ffdd, [4, 5]⟩,
  ⟨16183, decodePositions 8 0xa58d946c55e82f3d03e4cf589595512ee1d8f0, [0, 2, 4, 5, 7, 8]⟩,
  ⟨16192, (2 ^ 181084) ||| (2 ^ 463324), [2, 4]⟩,
  ⟨16210, (2 ^ 112696) ||| (2 ^ 146093) ||| (2 ^ 153016) ||| (2 ^ 213496), [4, 5]⟩,
  ⟨16212, (2 ^ 79492) ||| (2 ^ 402052), [0]⟩,
  ⟨16223, decodePositions 6 0x25225c9e33445887f6f0efc59d973, [0, 1]⟩,
  ⟨16253, (2 ^ 143345) ||| (2 ^ 157611) ||| (2 ^ 177771) ||| (2 ^ 445745), [2, 7]⟩,
  ⟨16254, decodePositions 11 0x156bdaad5bd5ab2ab55d56a693345a55e84300e78d5c1fa582ea8, [3, 6, 7, 8]⟩,
  ⟨16261, (2 ^ 120665) ||| (2 ^ 157659) ||| (2 ^ 160985) ||| (2 ^ 278619), [2, 7]⟩,
  ⟨16269, decodePositions 18 0x295c3cf6d78dcdd13e015236295da48eec91cc923972471a47d808f980dc161a99a2185c3b5000ff701fda, [0, 1, 2, 4, 5, 8, 9]⟩,
  ⟨16279, decodePositions 6 0x104ba1f4743d2ca76664673a0b974, [0, 1]⟩,
  ⟨16288, (2 ^ 201881) ||| (2 ^ 282521), [1]⟩,
  ⟨16307, decodePositions 8 0xab60556b6ead3b55a4b89f4a891d0ecd20f73c, [0, 1, 3, 6, 8]⟩,
  ⟨16311, decodePositions 6 0x2055eac1f444960891d4f1be1d9a5, [0, 1, 2, 4]⟩,
  ⟨16324, (2 ^ 117341) ||| (2 ^ 278621), [2, 4]⟩,
  ⟨16329, decodePositions 10 0x39983f32a7e3767c51bd33ee256e53c1e6766bc204e02fa5, [0, 2, 4, 5, 7]⟩,
  ⟨16355, decodePositions 6 0x3840221c404380a78eb0ecea994ed, [0, 1, 2, 4]⟩,
  ⟨16359, decodePositions 9 0x5e36cab61756b4aad3dd5a46629aa87010ecea00155, [0, 1, 3, 6, 8]⟩,
  ⟨16375, decodePositions 9 0x52c85a3778f82f533e2a56fc3d59876780ada715a7a, [0, 2, 4, 5, 7, 8]⟩,
  ⟨16384, (2 ^ 165964), [4]⟩,
  ⟨16393, decodePositions 11 0x1a57c74af4e95b9d2b23a557d192aa287b443be78e4c058a8013b, [0, 3, 6, 8]⟩,
  ⟨16409, decodePositions 8 0xde8aac52f5381aa521d4881a90194c57e91c15, [0, 1, 2, 4, 8, 9]⟩,
  ⟨16453, (2 ^ 153077) ||| (2 ^ 158933) ||| (2 ^ 179093), [4, 5]⟩,
  ⟨16471, decodePositions 6 0x2e9fa5c80c445e886a750b861d8e5, [0, 1]⟩,
  ⟨16480, (2 ^ 201701) ||| (2 ^ 282341), [1]⟩,
  ⟨16500, decodePositions 6 0x3135ed3a7da572b0fd553adea66d5, [2, 7]⟩,
  ⟨16512, (2 ^ 133371) ||| (2 ^ 139995) ||| (2 ^ 435771) ||| (2 ^ 442395), [0]⟩,
  ⟨16523, decodePositions 8 0xd2b6ba56cf4ad6e959b56a9a81bb4ecc09b869, [0, 4, 7, 8]⟩,
  ⟨16527, decodePositions 9 0x6f2edd2bf7a55574aa9e954d87e92f7ea50be69d921, [0, 2, 5, 8]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows19_checked : fifthRows19.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows19_sound : ∀ c, RowSound 5 c (savedLayer fifthRows19 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows19_checked

def fifthRows20 : List RecordedRow := [
  ⟨16532, decodePositions 21 0x694b9d296fa52c7231ae4633c8c5b9123f1ee2e3dc3c7b7b8a1bed43bd59b9ab36f566c653acbbb19479328d0a4a28c8bc77, [0, 1, 2, 3, 4, 6, 8]⟩,
  ⟨16550, (2 ^ 63077) ||| (2 ^ 143717) ||| (2 ^ 160815) ||| (2 ^ 402735), [3, 6]⟩,
  ⟨16570, decodePositions 6 0x1d2e7b97e32fd1e5c28cb07d15cc6, [8, 9]⟩,
  ⟨16579, (2 ^ 47894) ||| (2 ^ 47934), [8, 9]⟩,
  ⟨16592, decodePositions 16 0xe02e97e8aa45ba421aa6a0e8855e90abaa157342ae2438a83856870ac0e1561c2901e7a021ea, [3, 4, 7]⟩,
  ⟨16606, decodePositions 11 0x17e8b286f650de466ac8c06d17803adfc3593307e9a8b08b15ce6, [0, 2, 3, 5, 8]⟩,
  ⟨16656, (2 ^ 53) ||| (2 ^ 8652) ||| (2 ^ 69132) ||| (2 ^ 161333), [4, 5]⟩,
  ⟨16661, decodePositions 7 0x114d94eeb41dd630e1741c2c010fc804e5, [0, 1]⟩,
  ⟨16669, (2 ^ 49017) ||| (2 ^ 58137) ||| (2 ^ 223013) ||| (2 ^ 239885), [0, 1]⟩,
  ⟨16689, (2 ^ 109587) ||| (2 ^ 177099) ||| (2 ^ 217419) ||| (2 ^ 391827), [2, 4]⟩,
  ⟨16697, (2 ^ 234340) ||| (2 ^ 240635), [8, 9]⟩,
  ⟨16701, (2 ^ 230668) ||| (2 ^ 231707), [8, 9]⟩,
  ⟨16719, (2 ^ 164139) ||| (2 ^ 204459) ||| (2 ^ 325419) ||| (2 ^ 331362), [4, 5]⟩,
  ⟨16727, (2 ^ 331362) ||| (2 ^ 331790), [3]⟩,
  ⟨16735, (2 ^ 69298) ||| (2 ^ 270898) ||| (2 ^ 291058) ||| (2 ^ 452338), [2, 3, 4, 5]⟩,
  ⟨16744, decodePositions 8 0x758ccea7edd423b7e4b618f6bd7917065ad784, [4, 5]⟩,
  ⟨16753, (2 ^ 351) ||| (2 ^ 8774) ||| (2 ^ 161631), [4, 5]⟩,
  ⟨16768, decodePositions 8 0x6ff06df98dbd9c367915d736b880d7071ad733, [0, 1, 8, 9]⟩,
  ⟨16805, decodePositions 8 0x987132fdce5f9dcb0c26ff3adfab1bd68b6724, [0, 1, 8, 9]⟩,
  ⟨16813, (2 ^ 182836) ||| (2 ^ 199516) ||| (2 ^ 250919) ||| (2 ^ 259874), [0, 1]⟩,
  ⟨16862, decodePositions 5 0x4226e493dc6b1b8115700a54, [2, 3, 4, 5]⟩,
  ⟨16867, decodePositions 10 0x2b2b5d612aab9955567d77b5adf9f59e28b24e01184022a5, [0, 2, 4, 5, 8]⟩,
  ⟨16894, (2 ^ 170158) ||| (2 ^ 271142) ||| (2 ^ 331438) ||| (2 ^ 331622), [3, 6]⟩,
  ⟨16904, decodePositions 7 0x1b9c06fd60c8c1d6a23aace74d62090ec1, [2, 4, 5, 7]⟩,
  ⟨16938, (2 ^ 109767) ||| (2 ^ 331527) ||| (2 ^ 331560) ||| (2 ^ 452520), [3, 6]⟩,
  ⟨16954, decodePositions 8 0x6ff68dfa85bd81b669f2bb7a5734ca9e193f5f, [0, 1, 8, 9]⟩,
  ⟨16968, (2 ^ 69388) ||| (2 ^ 391948), [0]⟩,
  ⟨16988, decodePositions 6 0x1b33db62bb10f281c630297d84f3b, [0, 1]⟩,
  ⟨16993, (2 ^ 122391) ||| (2 ^ 122684) ||| (2 ^ 432313) ||| (2 ^ 432625), [0, 1]⟩,
  ⟨16998, decodePositions 21 0x6e75c65d68a91b952362a0585253aa45b548ac291365210ea411d478ea8eea51a44a34813ec227b384f65c43c70116e01b34, [0, 1, 4, 5, 8, 9]⟩,
  ⟨17009, (2 ^ 49147) ||| (2 ^ 50287) ||| (2 ^ 225566) ||| (2 ^ 226720), [8, 9]⟩,
  ⟨17013, decodePositions 10 0x2876d50ed67af98f5611e9ea301835a79e7ed70116d022d6, [2, 3, 6, 7, 8]⟩,
  ⟨17028, (2 ^ 69374) ||| (2 ^ 164093), [4, 5]⟩,
  ⟨17089, decodePositions 10 0x19ef2b304d6603acb2a58e50b1c71636cec63a4119300575, [0, 1, 8, 9]⟩,
  ⟨17094, decodePositions 8 0xac15757cbaaebf55d4b3d70c7aa44f4ed9e745, [3, 6]⟩,
  ⟨17105, (2 ^ 367738) ||| (2 ^ 371828) ||| (2 ^ 371878) ||| (2 ^ 372730), [0, 1, 8, 9]⟩,
  ⟨17109, decodePositions 7 0x17ebf8b0ee160342bee8576f08857022be, [2, 4, 6, 8, 9]⟩,
  ⟨17112, (2 ^ 271049), [3]⟩,
  ⟨17132, decodePositions 10 0x1779e2e090591f6b14ed2523249ed0a5f613cec1183022ad, [0, 2, 4, 5, 7]⟩,
  ⟨17150, (2 ^ 208733) ||| (2 ^ 271034) ||| (2 ^ 390173) ||| (2 ^ 452474), [2, 3, 4, 5]⟩,
  ⟨17155, decodePositions 8 0x61446bb5d5704ead19c1c5c6318d4603d0bc6f, [4, 5]⟩,
  ⟨17161, (2 ^ 77) ||| (2 ^ 8879) ||| (2 ^ 161357) ||| (2 ^ 452399), [4, 5]⟩,
  ⟨17168, decodePositions 14 0x39f42f3855e6a57cb07f73add28c5a1db70f2158158b01b55dbdab7f1559629ac9b, [2, 5]⟩,
  ⟨17177, (2 ^ 143717) ||| (2 ^ 150087) ||| (2 ^ 163877) ||| (2 ^ 452487), [4, 5]⟩,
  ⟨17182, decodePositions 12 0xb67ab6b16ed5b5dab6584356e7c15bebab7d496fa8acba14d26290e2b, [3, 4, 7]⟩,
  ⟨17235, decodePositions 6 0x2fd70249e04577243b80115000479, [0, 1]⟩,
  ⟨17242, (2 ^ 222905) ||| (2 ^ 224405), [0, 1]⟩,
  ⟨17330, decodePositions 54 0x399ed730cee5135c585b67e26810ad020ba040f4080df89eab64356c82ad8fd5b188ddbd08079e25a3bde877900ec9b199ef31ec45b0e8b46a168202c62c513e0a0ba54172a814b502849e4413bb6a77693c79478f14f1e19e3c1354466a868d3a89a74f33e3a67c6cced915b9a2b11c541689eeb10c9e0de421bc80378f86f18, [0, 1, 3, 6, 8, 9]⟩,
  ⟨17335, decodePositions 8 0x61ca0bc1416cd62c9a42d60c59f58ae7b15c06, [0, 1, 8, 9]⟩,
  ⟨17344, decodePositions 8 0x61a00bd3716c8e2ce6c3120c610c8b08515c96, [0, 1, 8, 9]⟩,
  ⟨17346, decodePositions 6 0x1820baf34f3f1bc5e95cb4c786f1e, [2, 4, 9]⟩,
  ⟨17382, (2 ^ 109098) ||| (2 ^ 451818), [8]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows20_checked : fifthRows20.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows20_sound : ∀ c, RowSound 5 c (savedLayer fifthRows20 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows20_checked

def fifthRows21 : List RecordedRow := [
  ⟨17387, (2 ^ 8334) ||| (2 ^ 17093) ||| (2 ^ 68814) ||| (2 ^ 218693), [2, 7]⟩,
  ⟨17397, (2 ^ 28458) ||| (2 ^ 36413) ||| (2 ^ 197693) ||| (2 ^ 199744), [8, 9]⟩,
  ⟨17403, decodePositions 14 0x39a177315fe51ddc5a9efc97d0cef9f12b1bdbd900aad9c55a578b455163be8f8d5, [0, 1, 3, 6, 8, 9]⟩,
  ⟨17410, (2 ^ 89071) ||| (2 ^ 94338) ||| (2 ^ 184661) ||| (2 ^ 198964), [8, 9]⟩,
  ⟨17425, decodePositions 21 0x50d08a01db1be2210643286d57b92a99354f06a8f1951b8ca370546dea8d8051572a29853f8ea7a0d4ee8c9dc013b58a76ad, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨17441, (2 ^ 472136) ||| (2 ^ 473540) ||| (2 ^ 482540) ||| (2 ^ 483800), [0, 1, 8]⟩,
  ⟨17453, (2 ^ 186424) ||| (2 ^ 193659) ||| (2 ^ 351126) ||| (2 ^ 354939), [8, 9]⟩,
  ⟨17461, (2 ^ 109206) ||| (2 ^ 451926), [8]⟩,
  ⟨17467, (2 ^ 69658) ||| (2 ^ 210006) ||| (2 ^ 330966) ||| (2 ^ 331738), [4, 5]⟩,
  ⟨17479, decodePositions 6 0x372b252ca8a19c86aa902054020e4, [8, 9]⟩,
  ⟨17488, (2 ^ 188643) ||| (2 ^ 197992) ||| (2 ^ 429812) ||| (2 ^ 430563), [8, 9]⟩,
  ⟨17542, (2 ^ 69523) ||| (2 ^ 149731) ||| (2 ^ 150163) ||| (2 ^ 452563), [4, 5]⟩,
  ⟨17550, (2 ^ 8370) ||| (2 ^ 16923) ||| (2 ^ 178203), [2, 7]⟩,
  ⟨17560, decodePositions 8 0x75f6eeb2b1d5a5b761761b96bd7916c4bacd95, [0, 1, 8, 9]⟩,
  ⟨17612, decodePositions 21 0x50c9aa192cf465183ec304905e880bc3e175c7ae94f5ccceb981d6da1adb4058f20b130d62601f91c2b7281bd70104d02096, [0, 2, 3, 4, 5, 7, 9]⟩,
  ⟨17630, (2 ^ 12173) ||| (2 ^ 330920) ||| (2 ^ 334733) ||| (2 ^ 451880), [8, 9]⟩,
  ⟨17635, (2 ^ 131276) ||| (2 ^ 138903) ||| (2 ^ 193613) ||| (2 ^ 199383), [8, 9]⟩,
  ⟨17657, decodePositions 8 0x99c673108e5f29ca6a361b38bd6cd6cc4ace23, [0, 1, 8, 9]⟩,
  ⟨17676, decodePositions 14 0x372e251ae4a1a890841160dfac1b657deaaab85455827eed4f9229e7412b1224884, [0, 1, 2, 3, 8, 9]⟩,
  ⟨17687, decodePositions 9 0x50da2a1a7cc11ad687f95c9c2b8b85715010d10213e, [3, 6, 9]⟩,
  ⟨17726, decodePositions 8 0x61df2bbf916cb1aca1119c183274c64520b223, [0, 1, 8, 9]⟩,
  ⟨17730, (2 ^ 69764) ||| (2 ^ 169796), [4, 5]⟩,
  ⟨17738, decodePositions 14 0x39a2f7318fe523dc5b5efcafc6f9f63fcab665569462d12458e9a3e294108f80c65, [0, 1, 3, 6, 8, 9]⟩,
  ⟨17754, (2 ^ 89119) ||| (2 ^ 92190) ||| (2 ^ 184613) ||| (2 ^ 201184), [8, 9]⟩,
  ⟨17784, decodePositions 8 0x412188134d0088a005b18c223156c60f10bc4b, [4, 5]⟩,
  ⟨17791, decodePositions 5 0x5f9fca5eab436f2381e04355, [2, 3, 4, 7]⟩,
  ⟨17800, decodePositions 8 0xd4c69a706b48f7e91e374b2adf9bdbf31b7896, [2, 7]⟩,
  ⟨17804, decodePositions 6 0x2fc7451062a19511bca01231020a8, [2, 3, 4, 5]⟩,
  ⟨17838, decodePositions 12 0xdcc49085915a74ab067560bca8375452827dbd4f6d29e5c0201e021a4, [0, 1, 3, 4, 8, 9]⟩,
  ⟨17853, decodePositions 10 0x286cf50d425e6e6b427cfd1215c3c2b7f856fd010cf02142, [2, 3, 6, 9]⟩,
  ⟨17868, decodePositions 21 0x5ec9d842b0b01455e12aa0655253aa35994698a8d2d51a40a2bc54544a7b754f2fa9dd053b9ea76e64ed404376010cc0145d, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨17879, (2 ^ 472280) ||| (2 ^ 472676) ||| (2 ^ 475016) ||| (2 ^ 476276), [0, 1, 8]⟩,
  ⟨17887, decodePositions 8 0xe69c7c5bee1fb6b04fd5e6ea6ac0c1fd682143, [8, 9]⟩,
  ⟨17896, decodePositions 8 0xe6907c5d6e8d5ad0da385ceac11b579d29ab63, [8, 9]⟩,
  ⟨17898, decodePositions 58 0x399edf1617dc9c3b936771dbee3b3dc765b8eb77125ed99fda25fb3f1f6731ece5fd9cbdb396763c9ec62bb54376a77ed4ecd8c5797bb72f67e5eccca0178403ef12d5de40b76356ec62dd7d5b6e0ad8755a082a4f254662a8cc151980a32f9458ea89f5513daa0ab540a2a79114ef529d9153b20a76404ec7c676c4adcd93dd7162ea2c5c4589a8a901, [0, 1, 3, 6, 8, 9]⟩,
  ⟨17961, (2 ^ 218585) ||| (2 ^ 451988), [2, 7]⟩,
  ⟨17998, decodePositions 8 0xba5916ae6ad4fbd8ddf61c10bbd556c6aac91f, [0, 1, 8, 9]⟩,
  ⟨18056, decodePositions 16 0xddc797f38a3c1e4246267a78943f125f1202424047a808ed011c910e20e6ca1cd9039b18735c, [2, 3, 5]⟩,
  ⟨18070, decodePositions 8 0x8e648c0c9d773e2dd0b5999057e78af2f110dc, [0, 4, 7, 8]⟩,
  ⟨18073, decodePositions 8 0x3c20a78318ef0c1dd411848e308f453028a5c6, [0, 1, 8, 9]⟩,
  ⟨18103, (2 ^ 69894) ||| (2 ^ 291654) ||| (2 ^ 387653), [3, 6]⟩,
  ⟨18106, (2 ^ 2573) ||| (2 ^ 9366) ||| (2 ^ 163853) ||| (2 ^ 385613), [2, 7]⟩,
  ⟨18126, (2 ^ 4324) ||| (2 ^ 9511) ||| (2 ^ 205924) ||| (2 ^ 291751), [3, 6]⟩,
  ⟨18152, (2 ^ 124084) ||| (2 ^ 137341) ||| (2 ^ 472710) ||| (2 ^ 480061), [8, 9]⟩,
  ⟨18166, decodePositions 6 0x288ed50f4684b34a6f6812ed02346, [8, 9]⟩,
  ⟨18196, (2 ^ 122972) ||| (2 ^ 123255) ||| (2 ^ 432937) ||| (2 ^ 433249), [0, 1]⟩,
  ⟨18201, (2 ^ 49447) ||| (2 ^ 49987) ||| (2 ^ 225854) ||| (2 ^ 226432), [8, 9]⟩,
  ⟨18204, decodePositions 21 0x6e99cbe2391ce715aa72b54c567e0a4b7d4950a9173522b4a4105478ca8ee851dbca360946c027da84fb0c9ecb1262e2401c, [0, 1, 2, 7, 8, 9]⟩,
  ⟨18215, decodePositions 9 0x5111aa222cf5f11eb0a3d58c5dbd6b58fc128d02516, [3, 5, 6, 8]⟩,
  ⟨18216, decodePositions 8 0xb59776b13ac6f6d8dc73c2fe780e0ee769dcc7, [0, 1, 8, 9]⟩,
  ⟨18233, (2 ^ 141293) ||| (2 ^ 150608), [2]⟩,
  ⟨18241, (2 ^ 208072) ||| (2 ^ 271555) ||| (2 ^ 389512) ||| (2 ^ 452995), [2, 3, 4, 7]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows21_checked : fifthRows21.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows21_sound : ∀ c, RowSound 5 c (savedLayer fifthRows21 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows21_checked

def fifthRows22 : List RecordedRow := [
  ⟨18257, decodePositions 8 0x9c37f30dfe6121ca6a361958c24fd6f042ce23, [2, 7]⟩,
  ⟨18267, decodePositions 8 0xddd517f4aa39b5424aa67b50a80a0d75511668, [2, 4, 5, 7]⟩,
  ⟨18300, (2 ^ 132363) ||| (2 ^ 140950) ||| (2 ^ 351834) ||| (2 ^ 352158), [8, 9]⟩,
  ⟨18303, decodePositions 5 0x510de9da791cd793b9e24c1e, [2, 7]⟩,
  ⟨18311, decodePositions 8 0xdd034f5781eaec3d49c7a928a6b78126f0239a, [8, 9]⟩,
  ⟨18321, (2 ^ 164152) ||| (2 ^ 291668), [2, 7]⟩,
  ⟨18372, (2 ^ 110395) ||| (2 ^ 271675), [3, 7]⟩,
  ⟨18383, decodePositions 10 0x181822dd3059796b16cd268da4cbf3bf16765cc12ed8257f, [0, 2, 4, 5, 7]⟩,
  ⟨18446, (2 ^ 126243) ||| (2 ^ 133028) ||| (2 ^ 186723) ||| (2 ^ 191035), [8, 9]⟩,
  ⟨18451, decodePositions 6 0x3743e5117ba1ff86b6f012bd823fc, [8, 9]⟩,
  ⟨18461, (2 ^ 121731) ||| (2 ^ 122996) ||| (2 ^ 182211) ||| (2 ^ 191035), [0, 1]⟩,
  ⟨18476, decodePositions 7 0x1804f6fec5b38cb53dfaa6d2cd95e9af0b, [2, 4, 5, 7]⟩,
  ⟨18478, (2 ^ 122799) ||| (2 ^ 132896) ||| (2 ^ 183279) ||| (2 ^ 193613), [0, 1]⟩,
  ⟨18480, (2 ^ 29110) ||| (2 ^ 29468) ||| (2 ^ 29648) ||| (2 ^ 29710), [0, 8, 9]⟩,
  ⟨18487, decodePositions 6 0x39c9bf2f2b5ade8b347412f981235, [0, 1, 4]⟩,
  ⟨18496, decodePositions 8 0x988c730cce61914a6db6fef0dfd51bf2d37475, [3, 6]⟩,
  ⟨18500, decodePositions 18 0x3746e5fd50a2221441714d88266204b86e90a6120efa306f4605a8bc0d176222e1745bae8b2a516361109c, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨18560, decodePositions 6 0x212ce24d1c464186be7012ee00acc, [2, 3, 4, 7]⟩,
  ⟨18574, decodePositions 10 0x35a49e9ab2d3285a36dd81c9adcb759f18b302012ec8257a, [0, 2, 4, 7, 8]⟩,
  ⟨18581, decodePositions 8 0xb433b649fec89c58c8362618c20556e6eac7c3, [2, 7]⟩,
  ⟨18589, (2 ^ 70148) ||| (2 ^ 271748) ||| (2 ^ 291908) ||| (2 ^ 453188), [2, 3, 4, 7]⟩,
  ⟨18626, decodePositions 16 0xea34bcdf8f9b0af2e77dd3371ce6e1476b01855de32bb9f56e86a9f2d35db6455b414968251b, [3, 4, 7]⟩,
  ⟨18631, (2 ^ 2621) ||| (2 ^ 9596) ||| (2 ^ 163901) ||| (2 ^ 453116), [2, 7]⟩,
  ⟨18640, (2 ^ 141221) ||| (2 ^ 150810) ||| (2 ^ 161381) ||| (2 ^ 453210), [2, 7]⟩,
  ⟨18642, decodePositions 12 0xbe11b71db6d74ddae23b5c3b1cc8e1231b8b6d6f63adea45bd469a20d, [2, 3, 5]⟩,
  ⟨18651, (2 ^ 121397) ||| (2 ^ 122958) ||| (2 ^ 465678) ||| (2 ^ 471313), [0, 1]⟩,
  ⟨18662, (2 ^ 183341) ||| (2 ^ 201195) ||| (2 ^ 432781) ||| (2 ^ 443115), [0, 1]⟩,
  ⟨18679, (2 ^ 4385) ||| (2 ^ 9560) ||| (2 ^ 205985) ||| (2 ^ 291800), [3, 6]⟩,
  ⟨18697, decodePositions 8 0xd355ba6a7f4cade97f53c29a77f90ee939dd1d, [0, 1, 8, 9]⟩,
  ⟨18713, (2 ^ 233021) ||| (2 ^ 241653) ||| (2 ^ 372187) ||| (2 ^ 372367), [8, 9]⟩,
  ⟨18730, (2 ^ 70200) ||| (2 ^ 219039) ||| (2 ^ 339999), [2, 7]⟩,
  ⟨18742, (2 ^ 110520) ||| (2 ^ 332151) ||| (2 ^ 332280) ||| (2 ^ 453111), [3, 6]⟩,
  ⟨18760, (2 ^ 70242) ||| (2 ^ 206621) ||| (2 ^ 292002) ||| (2 ^ 388061), [3, 6]⟩,
  ⟨18763, (2 ^ 110562) ||| (2 ^ 290033), [4, 5]⟩,
  ⟨18774, (2 ^ 90414) ||| (2 ^ 92829) ||| (2 ^ 123964) ||| (2 ^ 133149), [8, 9]⟩,
  ⟨18779, (2 ^ 70254) ||| (2 ^ 214132) ||| (2 ^ 332334) ||| (2 ^ 335092), [4, 5]⟩,
  ⟨18789, decodePositions 6 0x2891750ea8844d0a62a01317022a8, [8, 9]⟩,
  ⟨18797, decodePositions 8 0xbfc9b160b526a6a30ed3c460788ac3a67074c4, [0, 1]⟩,
  ⟨18805, (2 ^ 50061) ||| (2 ^ 50721) ||| (2 ^ 224237) ||| (2 ^ 232505), [0, 1]⟩,
  ⟨18812, (2 ^ 110541) ||| (2 ^ 149633) ||| (2 ^ 150861) ||| (2 ^ 211341), [2, 7]⟩,
  ⟨18857, (2 ^ 145865) ||| (2 ^ 150987) ||| (2 ^ 206345) ||| (2 ^ 292107), [3, 6]⟩,
  ⟨18858, (2 ^ 289920) ||| (2 ^ 330240) ||| (2 ^ 332427) ||| (2 ^ 392907), [4, 5]⟩,
  ⟨18864, (2 ^ 126123) ||| (2 ^ 137470) ||| (2 ^ 247083) ||| (2 ^ 250893), [8, 9]⟩,
  ⟨18875, decodePositions 5 0x52f84a25bcd5c11356224e1e, [2, 7]⟩,
  ⟨18884, decodePositions 5 0x6ebdca26b943c34d88e0230d, [8, 9]⟩,
  ⟨18892, decodePositions 12 0xa250d3d475ada4b30516594acb2658e36b1a2f631f2c63b526e32305d, [0, 1, 2, 8, 9]⟩,
  ⟨18897, (2 ^ 366802) ||| (2 ^ 371830) ||| (2 ^ 372728), [1, 8, 9]⟩,
  ⟨18900, decodePositions 8 0xac3c75867aaff755e833d77a7a4b8f4389e783, [3, 6]⟩,
  ⟨18911, decodePositions 7 0x11ceb99d2f161e42c05857db0aee20252e, [2, 4, 6, 8, 9]⟩,
  ⟨18941, decodePositions 8 0x981133010e51c54a3703c4a2782b4ef651deb0, [0, 1, 8, 9]⟩,
  ⟨18988, (2 ^ 213904) ||| (2 ^ 271890), [4, 5]⟩,
  ⟨18990, (2 ^ 135310) ||| (2 ^ 138003) ||| (2 ^ 351462) ||| (2 ^ 352530), [8, 9]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows22_checked : fifthRows22.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows22_sound : ∀ c, RowSound 5 c (savedLayer fifthRows22 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows22_checked

def fifthRows23 : List RecordedRow := [
  ⟨19005, decodePositions 8 0x843ccf5d51eba63d3287a6406c048132902226, [8, 9]⟩,
  ⟨19024, (2 ^ 145804) ||| (2 ^ 151033) ||| (2 ^ 206284) ||| (2 ^ 292153), [3, 6]⟩,
  ⟨19026, (2 ^ 211462) ||| (2 ^ 270694), [2, 7]⟩,
  ⟨19035, decodePositions 8 0xafe7f5848eb07b556ec74d7edf9b1bc4a37888, [2, 7]⟩,
  ⟨19042, (2 ^ 292022) ||| (2 ^ 392822), [3, 7]⟩,
  ⟨19046, decodePositions 8 0x996eb32ae2605dcbb124130081ad502fc20494, [4, 5]⟩,
  ⟨19051, decodePositions 6 0x2895cd09d26747244be4135c81dd2, [2, 3, 4, 5]⟩,
  ⟨19058, decodePositions 8 0x9870f30d3e5fbacabfa6ff32deb55bd4c36bec, [0, 1, 8, 9]⟩,
  ⟨19074, (2 ^ 183772) ||| (2 ^ 191992) ||| (2 ^ 251783) ||| (2 ^ 252170), [0, 1]⟩,
  ⟨19080, (2 ^ 29048) ||| (2 ^ 29410) ||| (2 ^ 30010) ||| (2 ^ 30068), [0, 8, 9]⟩,
  ⟨19087, decodePositions 8 0x988b53114e6195ca5a36fef4df961bf14375ad, [3, 6]⟩,
  ⟨19096, decodePositions 7 0x1ce95f982bd13139fedab60b1672a8ffad, [0, 1, 2, 3]⟩,
  ⟨19100, decodePositions 18 0x2895a50eb88e271089e19d1a270474a4209113d20142306f4605a8bc0d176222e1745bae8b2a516361b074, [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨19112, decodePositions 8 0x7a79cf2441e475bc0076fe80de941bd15b6b15, [0, 1, 8, 9]⟩,
  ⟨19133, decodePositions 6 0x2ffa524e4a45fe244d281385008b1, [0, 1]⟩,
  ⟨19141, (2 ^ 223985) ||| (2 ^ 224585), [0, 1]⟩,
  ⟨19147, (2 ^ 69006) ||| (2 ^ 211594) ||| (2 ^ 331086) ||| (2 ^ 332554), [2, 7]⟩,
  ⟨19169, (2 ^ 151028) ||| (2 ^ 213845), [5]⟩,
  ⟨19174, (2 ^ 171062) ||| (2 ^ 271774) ||| (2 ^ 332254) ||| (2 ^ 332342), [3, 6]⟩,
  ⟨19204, (2 ^ 70427) ||| (2 ^ 392987), [0]⟩,
  ⟨19209, decodePositions 6 0x1b559b636f435167fd6cf0799d9af, [0, 1]⟩,
  ⟨19219, (2 ^ 151123) ||| (2 ^ 269975) ||| (2 ^ 290135), [4, 5]⟩,
  ⟨19229, decodePositions 6 0x2ffce51d24a26b91d77018920275c, [2, 3, 4, 5]⟩,
  ⟨19232, decodePositions 8 0x74d66e790dc48db889a439e6869990cf421483, [2, 7]⟩,
  ⟨19237, decodePositions 8 0x726c8dfed9bba1b771f429a47dd2cf6c19ed5f, [4, 5]⟩,
  ⟨19246, decodePositions 5 0x5f900a25b743300136d820c0, [2, 3, 7]⟩,
  ⟨19251, decodePositions 8 0x71236e2399b571b6a9b3c2467836cefb11dee5, [0, 1, 8, 9]⟩,
  ⟨19283, (2 ^ 178623) ||| (2 ^ 218943) ||| (2 ^ 332606) ||| (2 ^ 339903), [2, 7]⟩,
  ⟨19295, (2 ^ 332178) ||| (2 ^ 332606), [3]⟩,
  ⟨19341, decodePositions 8 0xe7347ce5bf9835f1ca36fed6ded05bd34b6ba3, [0, 1, 8, 9]⟩,
  ⟨19396, decodePositions 8 0xd3827a70274ca8e97e73c27677f54ef4a9de88, [0, 1, 8, 9]⟩,
  ⟨19401, (2 ^ 235917) ||| (2 ^ 238757) ||| (2 ^ 371767) ||| (2 ^ 372787), [8, 9]⟩,
  ⟨19481, decodePositions 8 0x75710ea871c670365751301025a70385086f2d, [0, 1, 8, 9]⟩,
  ⟨19514, decodePositions 59 0x1a588b4b0c5f8a1bb6a3659a6c64a58c8fb15db4f7529ee7cbda297b312eb46594ec51916de52d9551b2a7b63ad65480ca8f993b8b2068640ccc7b158b4bb169362d24c5a418b473168d629d8c53a989e0313be3b72876e3c865190c9f2193c43270864d10c99216ee42dc884e9909ce2033e40668801a8f7891ec463d8785ef10bdd8176222cb74379106f18, [0, 1, 3, 6, 8, 9]⟩,
  ⟨19519, decodePositions 12 0xdd24b85aa63992ba0a87414ce7cd5c6c4ab4691844c308705fb68b889, [2, 3, 5]⟩,
  ⟨19528, decodePositions 12 0xc07131c1b610d6ba0a971b10e3619c5fe9b5091844a2fdb85fb20b5d1, [3, 4, 7]⟩,
  ⟨19574, decodePositions 8 0x9a6033107a613bcbb6375e48ea949d0363700d, [3, 6]⟩,
  ⟨19579, decodePositions 10 0x20ef1b703c6e014dba91b31aa83cd17ce62ef445dcf8b1c9, [0, 1, 2, 4, 8, 9]⟩,
  ⟨19624, decodePositions 8 0xae74d5987eb0b353e83758f2eac39c6cfb6603, [0, 1, 8, 9]⟩,
  ⟨19640, decodePositions 8 0xd5571a9acf4d99e969974300e5ce1c999b6629, [0, 1, 8, 9]⟩,
  ⟨19662, decodePositions 21 0x6e99ebfabd4a7c2888f352ce6a598d45c9a5e0b47ba686aad0991a10832c5c6567acac25958132b0065060c6ca18ba82b3f0, [0, 1, 2, 7, 8, 9]⟩,
  ⟨19677, decodePositions 22 0x26d1dcc672984bd2fcbe5ec14bd11979bf2f35e5e6acbcd39799d2f32e5db7c9f4f71b0edf50dbcf2379c16f37ade619bc2bb6fe7, [3, 5, 6, 8, 9]⟩,
  ⟨19682, decodePositions 16 0x9b5af31a5e611dcbf5397b2f2f41e5e53cbc8f74108e32f1bf0837ab06f440de641bc9837918, [2, 4, 5, 7]⟩,
  ⟨19687, decodePositions 8 0x9bdd730886606dcbeab74182e5e35c92e365bc, [0, 1, 8, 9]⟩,
  ⟨19696, decodePositions 8 0x9ac7f30e4e5fb4cbe7b757a0eab75c6b8b664c, [0, 1, 8, 9]⟩,
  ⟨19698, decodePositions 56 0xe67bfc9beefb07d962db2c5365402c62a4bddf9761b2ec2e587dc6ee38db6f1b6d636d9c6dae8d8951b11a31d1c62778b3971465e2763c4ec589d8713af9e8cfbc4bb6dddadbba5b6e036514667b8ca9099520b2a406547ac9dc190173202a63d88c75798eaeb1d5c63ab2c5a418a942d04058f2851a009eea0f8ec17c3e2ed345da58b13b, [0, 1, 3, 6, 8, 9]⟩,
  ⟨19709, (2 ^ 69213) ||| (2 ^ 111712) ||| (2 ^ 172192) ||| (2 ^ 290973), [2, 3, 4, 5]⟩,
  ⟨19717, decodePositions 8 0x7f296fd98de98ebcedb75516e9e8dc67036f64, [4, 5]⟩,
  ⟨19828, decodePositions 21 0x5fb1e8453cd7295ada9354316a778d4b61a0f7341ec67bb4cbad1956cb2aad65544caa8193e8318b862de06d060152c022de, [0, 1, 4, 5, 8, 9]⟩,
  ⟨19833, decodePositions 22 0x26d054c703983cf3007a5eb7cbd5297a832f4de5e9acbd3397a5d2f3ee5de7c9faf7414edea2dbd0a379616f2bade559bbfbb6f87, [3, 6, 7, 8, 9]⟩,
  ⟨19849, decodePositions 21 0x5f9aa84254d7745ae3f33e50655cccaa8193eeb1b046349cc5e7d8bcb3175f62e52c5bc98b7831466628409e5f410b50037d, [0, 1, 2, 4, 8, 9]⟩,
  ⟨19865, (2 ^ 48874) ||| (2 ^ 49210) ||| (2 ^ 50228) ||| (2 ^ 54814), [0, 1, 8, 9]⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fifthRows23_checked : fifthRows23.all (fun r => r.checkByLane fourthLayer) = true := by
  decide +kernel

theorem fifthRows23_sound : ∀ c, RowSound 5 c (savedLayer fifthRows23 c) :=
  checkedBatchByLane_sound fourthLayer_sound fifthRows23_checked


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
