module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for positions in the A coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixPointWords168 : List CosetSolutionWord := [
  ⟨(34800, 4351, 8), 17, 0x4b428206068312c23ccf⟩,
  ⟨(34800, 4351, 9), 17, 0x2829c4810f1441a96a831⟩,
  ⟨(34800, 4351, 10), 17, 0x91a42451561480cd0ae09⟩,
  ⟨(34800, 4351, 11), 17, 0x434892060b8310c0bd6f⟩,
  ⟨(34850, 2536, 0), 17, 0xd384cd824e0804e568607⟩,
  ⟨(34850, 2536, 3), 17, 0xd38561221435342d29c30⟩,
  ⟨(34850, 2536, 4), 17, 0x10509a4501302c14450208⟩,
  ⟨(34850, 2536, 9), 17, 0xd38a043810d2b4e4381a9⟩,
  ⟨(34850, 2536, 11), 17, 0xd0a2068342b3904619c08⟩,
  ⟨(34850, 9352, 0), 17, 0x5b4d00c08b721817ade7⟩,
  ⟨(34850, 12641, 3), 17, 0x10384cd824e2684e38120a⟩,
  ⟨(34850, 17657, 0), 17, 0x81a501590f0201650b48a⟩,
  ⟨(34850, 17657, 2), 17, 0x10390c122c6d3a88a03427⟩,
  ⟨(34850, 17657, 5), 17, 0xd505455408d2a60d410ed⟩,
  ⟨(34850, 17657, 6), 17, 0x70b4ad3860712081490ed⟩,
  ⟨(34850, 17657, 7), 17, 0xd51161218703a8870402a⟩
]

private theorem aPrefixPointWords168_checked : aPrefixPointWords168.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords169 : List CosetSolutionWord := [
  ⟨(34850, 17657, 11), 17, 0x13402b8342a3104b140a8⟩,
  ⟨(34866, 4801, 1), 17, 0x23120d54089609847018b⟩,
  ⟨(34866, 4801, 3), 17, 0xa229a5685aa2a20d484f0⟩,
  ⟨(34866, 4801, 10), 17, 0x2591b03b48888a2478226⟩,
  ⟨(34866, 18257, 8), 15, 0x2c898120159c0b140a8⟩,
  ⟨(34866, 20224, 1), 17, 0xd5116070e2a63ce13b00c⟩,
  ⟨(34866, 20224, 5), 17, 0xd390c122c0a811a5390ed⟩,
  ⟨(34866, 20224, 6), 17, 0xd390c122c0a811a55054d⟩,
  ⟨(34866, 20224, 10), 17, 0x10390c078d877454154411⟩,
  ⟨(34866, 20945, 0), 17, 0x62342d3056708cc380167⟩,
  ⟨(34866, 20945, 1), 17, 0x724010511a712c813114d⟩,
  ⟨(34866, 20945, 8), 17, 0xb09c2d0a02b384661b4a8⟩,
  ⟨(34866, 20945, 10), 17, 0xd385405408d29a0d5914d⟩,
  ⟨(34866, 20945, 11), 16, 0x434298342a4100903466⟩,
  ⟨(34866, 21905, 2), 17, 0x72344d512070220d484ed⟩,
  ⟨(34866, 21905, 3), 17, 0xd38521219428054280607⟩
]

private theorem aPrefixPointWords169_checked : aPrefixPointWords169.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords170 : List CosetSolutionWord := [
  ⟨(34866, 21905, 4), 17, 0x72344d5120702481404ed⟩,
  ⟨(34866, 21905, 7), 17, 0x1038542534901a481404ed⟩,
  ⟨(34866, 21905, 9), 17, 0x1038542534901a20d484ed⟩,
  ⟨(34866, 21905, 11), 17, 0xb0c0e1340290b40903466⟩,
  ⟨(34890, 4369, 0), 17, 0x2440815120b1305003849⟩,
  ⟨(34890, 4369, 1), 17, 0x24860d5402b715c160dc8⟩,
  ⟨(34890, 4369, 3), 17, 0x24c081386061b0702b868⟩,
  ⟨(34890, 4369, 8), 17, 0x24120d5408803c0d14408⟩,
  ⟨(34890, 4369, 11), 17, 0x24c081391a903c0d14408⟩,
  ⟨(35210, 35641, 3), 17, 0x25b481385a82bcad1c4a6⟩,
  ⟨(35210, 35641, 8), 17, 0x23120d534861305003846⟩,
  ⟨(35644, 29136, 0), 17, 0x4c145409446ada702c69⟩,
  ⟨(35644, 29136, 8), 17, 0x44b4c3821b01340a01121⟩,
  ⟨(35644, 29136, 9), 17, 0x25b4c15060d11867020a8⟩,
  ⟨(36460, 2229, 9), 17, 0x4341040aa082c08a1a4a9⟩,
  ⟨(36460, 2229, 10), 17, 0x8286044354480da812ca7⟩
]

private theorem aPrefixPointWords170_checked : aPrefixPointWords170.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords171 : List CosetSolutionWord := [
  ⟨(36460, 8080, 2), 17, 0x281c490404b0342b69c2a⟩,
  ⟨(36460, 8080, 3), 16, 0x434c2234c0384aa80161⟩,
  ⟨(36460, 8080, 6), 17, 0x281ca61b4a81c08b82130⟩,
  ⟨(36460, 8080, 8), 17, 0x4605644b1044282d091e3⟩,
  ⟨(36460, 8080, 9), 17, 0x281c490404b0342b6a887⟩,
  ⟨(36460, 8080, 10), 17, 0x281a2079222799a1490f0⟩,
  ⟨(36460, 34965, 0), 17, 0x86982a0a08d1b4e08248a⟩,
  ⟨(36465, 33048, 2), 17, 0x591cb7a9897a48668550⟩,
  ⟨(36465, 33048, 6), 17, 0x224090404b029a14c08b⟩,
  ⟨(36468, 5160, 4), 17, 0x4b4a90286b018888054d⟩,
  ⟨(36479, 849, 1), 17, 0xe14067802043b8871a8f0⟩,
  ⟨(36479, 849, 2), 16, 0x684e3821435060069cab⟩,
  ⟨(36479, 849, 5), 17, 0xa685a06a04a234aa1aa09⟩,
  ⟨(36479, 849, 6), 17, 0xc0b0e02380e3b54350da4⟩,
  ⟨(36479, 849, 10), 17, 0xe14067802043b8871b547⟩,
  ⟨(36479, 5161, 0), 17, 0x23344b1a8091a5a60c144⟩
]

private theorem aPrefixPointWords171_checked : aPrefixPointWords171.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords172 : List CosetSolutionWord := [
  ⟨(36479, 6503, 3), 17, 0xe3887138e0221c8f230e4⟩,
  ⟨(36479, 20084, 0), 17, 0x70a8e2385a0681645c0c4⟩,
  ⟨(37087, 16, 0), 17, 0xc2b4e509e050b1e76bc6d⟩,
  ⟨(37087, 10814, 0), 17, 0xc500af5160022891238e1⟩,
  ⟨(37087, 10814, 9), 17, 0x7228ec505a281cb003010⟩,
  ⟨(37087, 15250, 2), 17, 0x24bcf00bdaa0920a244cd⟩,
  ⟨(37087, 15250, 3), 17, 0x258941801418354d2010d⟩,
  ⟨(37087, 15250, 4), 17, 0x71182a6a40d440cb0a0ab⟩,
  ⟨(37087, 15250, 5), 17, 0xe3a80a10e23804ea0b0ef⟩,
  ⟨(37087, 15250, 7), 17, 0xe3a9ca709c13bc9039225⟩,
  ⟨(37087, 15250, 9), 17, 0x7685a26ac07234672a9a6⟩,
  ⟨(37087, 15250, 10), 17, 0x15c105520aa1c0e26910d⟩,
  ⟨(37087, 15250, 11), 16, 0x585425348d021a81ae05⟩,
  ⟨(37094, 28161, 0), 17, 0xb13520434462b4ed01550⟩,
  ⟨(37094, 28161, 2), 16, 0x589a9021a2301b02360a⟩,
  ⟨(37094, 28161, 3), 17, 0x3408683489208c269525⟩
]

private theorem aPrefixPointWords172_checked : aPrefixPointWords172.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords173 : List CosetSolutionWord := [
  ⟨(37094, 28161, 4), 17, 0x305a6834882096281505⟩,
  ⟨(37094, 28161, 5), 17, 0x440e01395a60a1a90b448⟩,
  ⟨(37094, 28161, 6), 17, 0x305ab205a92096281505⟩,
  ⟨(37094, 28161, 7), 17, 0xb13520434462b60219db0⟩,
  ⟨(37094, 28161, 8), 17, 0x401a3314ca2342d404c3⟩,
  ⟨(37094, 28161, 9), 17, 0xb13520434461b4ed00d50⟩,
  ⟨(37094, 28161, 11), 17, 0xb13520434462c0f00154d⟩,
  ⟨(37096, 17585, 0), 17, 0x581207130702b8a8684e1⟩,
  ⟨(37096, 17585, 10), 17, 0x53c02358ce54810a81141⟩,
  ⟨(37099, 4607, 1), 17, 0x81a024394c1400c169888⟩,
  ⟨(37099, 4607, 4), 17, 0x44029205a62010080d63⟩,
  ⟨(37099, 4607, 6), 17, 0x485a8205a62010080d63⟩,
  ⟨(37099, 4607, 8), 17, 0x589a548ce92342d58525⟩,
  ⟨(37099, 4607, 10), 17, 0x33b1053406e5344d50930⟩,
  ⟨(37100, 5160, 3), 17, 0x434a90286b02da824141⟩,
  ⟨(37100, 5160, 5), 17, 0x220080344601e014348b⟩
]

private theorem aPrefixPointWords173_checked : aPrefixPointWords173.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords174 : List CosetSolutionWord := [
  ⟨(37100, 5160, 9), 17, 0x22c90405a70185002008⟩,
  ⟨(37127, 3645, 6), 17, 0x45346b228c46812d2b448⟩,
  ⟨(37127, 3645, 7), 17, 0x81a60b228660208b0a204⟩,
  ⟨(37127, 3645, 9), 17, 0x550141594100356d390c4⟩,
  ⟨(37127, 3645, 11), 17, 0x55014159410034c43c164⟩,
  ⟨(37127, 17598, 4), 17, 0xf4454153cd11202654164⟩,
  ⟨(37127, 17598, 5), 17, 0x91c12d5c0ab011015852d⟩,
  ⟨(37127, 17598, 8), 17, 0xf4454153cd10052d4c164⟩,
  ⟨(37127, 17598, 9), 17, 0xf4454153cd11202869d24⟩,
  ⟨(37127, 17598, 10), 16, 0x38e0382c0d218276aca6⟩,
  ⟨(37127, 17598, 11), 17, 0x8035446c0e358d30490c4⟩,
  ⟨(37127, 18784, 5), 17, 0x2336081402d50d41534a7⟩,
  ⟨(37127, 18784, 6), 17, 0x2336080402d380e153467⟩,
  ⟨(37127, 18784, 11), 17, 0x2584893b0e169c8f2414c⟩,
  ⟨(37127, 31928, 10), 17, 0x61a9a040d4d58ce5500e3⟩,
  ⟨(37127, 31928, 11), 17, 0x76a0ad515a54c14330521⟩
]

private theorem aPrefixPointWords174_checked : aPrefixPointWords174.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords175 : List CosetSolutionWord := [
  ⟨(37140, 30955, 0), 17, 0x46910d305506acab128a8⟩,
  ⟨(37140, 30955, 3), 17, 0xa24050391aa02081440e1⟩,
  ⟨(37140, 30955, 5), 17, 0x46a8470c00680e0150206⟩,
  ⟨(37140, 30955, 8), 17, 0xd2356d484e40a04804066⟩,
  ⟨(37140, 30955, 9), 17, 0xd3960138d2d13427034cd⟩,
  ⟨(37140, 30955, 11), 17, 0x60b5415b4280c00804066⟩,
  ⟨(37140, 32371, 11), 16, 0x4c028834293900804066⟩,
  ⟨(37140, 34452, 3), 17, 0x82182d204f06a06801c6b⟩,
  ⟨(37140, 34452, 10), 17, 0x391a982588605eb7a9a6⟩,
  ⟨(37140, 34452, 11), 17, 0x922c903860d0a4492a846⟩,
  ⟨(37208, 12532, 0), 17, 0xa815a4389701c14438da9⟩,
  ⟨(37208, 12532, 1), 17, 0xd3860701c2d02e0d5b4e1⟩,
  ⟨(37208, 12532, 4), 17, 0x435e678589628244860b⟩,
  ⟨(37208, 12532, 5), 17, 0x10505aa0283001a0d340e4⟩,
  ⟨(37208, 12532, 9), 17, 0x8221a26960b6a60a1c121⟩,
  ⟨(37208, 12532, 10), 17, 0xd3860701c2d0188134141⟩
]

private theorem aPrefixPointWords175_checked : aPrefixPointWords175.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart21 : List CosetSolutionWord :=
  aPrefixPointWords168 ++
  aPrefixPointWords169 ++
  aPrefixPointWords170 ++
  aPrefixPointWords171 ++
  aPrefixPointWords172 ++
  aPrefixPointWords173 ++
  aPrefixPointWords174 ++
  aPrefixPointWords175

theorem aPrefixPointWordsPart21_checked : aPrefixPointWordsPart21.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart21,
    aPrefixPointWords168_checked,
    aPrefixPointWords169_checked,
    aPrefixPointWords170_checked,
    aPrefixPointWords171_checked,
    aPrefixPointWords172_checked,
    aPrefixPointWords173_checked,
    aPrefixPointWords174_checked,
    aPrefixPointWords175_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
