module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for repair positions in the AH coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def ahPrefixRepairWords0 : List CosetSolutionWord := [
  ⟨(92, 7413, 6), 18, 0xc550cc0584c4504c46a890⟩,
  ⟨(92, 7413, 7), 18, 0xc550cc03350d536090c0f0⟩,
  ⟨(240, 23032, 1), 18, 0x10351502440d05360b0b4ed⟩,
  ⟨(240, 23032, 4), 18, 0x1035150248504505048288d⟩,
  ⟨(1032, 14110, 5), 18, 0x10351502424890a02482e04⟩,
  ⟨(1032, 18541, 0), 18, 0xc5388c5819a6824280a889⟩,
  ⟨(1052, 20380, 0), 18, 0x27491426a02b09c8d310cd⟩,
  ⟨(1052, 20380, 1), 18, 0x27491426a02669e04590cd⟩,
  ⟨(1052, 20380, 7), 18, 0x8240f03114d30e053c14d⟩,
  ⟨(1388, 14823, 5), 18, 0xc0688c28054d4050482c24⟩,
  ⟨(2210, 21292, 3), 18, 0x10269523410e1540cd4b4e1⟩,
  ⟨(2210, 22003, 3), 18, 0xc080d65311445410d5b4e4⟩,
  ⟨(2244, 8877, 5), 18, 0x102695250b6088248651150⟩,
  ⟨(2244, 8877, 8), 18, 0x102695250b608821ab6a827⟩,
  ⟨(2244, 33744, 2), 18, 0x1033810582424684cd09a07⟩,
  ⟨(2244, 33744, 4), 18, 0x27591424402a22e0b22030⟩,
]

private theorem ahPrefixRepairWords0_checked :
    ahPrefixRepairWords0.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords1 : List CosetSolutionWord := [
  ⟨(2244, 33744, 11), 18, 0x102695253110d3b42d225a1⟩,
  ⟨(2244, 37968, 8), 18, 0x10280100310c4335644402a⟩,
  ⟨(2250, 21821, 3), 18, 0x8650542699a681e015b52d⟩,
  ⟨(2250, 21821, 6), 18, 0x27591428182909c304b52d⟩,
  ⟨(2250, 21821, 9), 18, 0x8650542699ab21c903352d⟩,
  ⟨(2472, 20571, 2), 18, 0x103381050a206820292208d⟩,
  ⟨(2472, 20571, 3), 18, 0xc550cc04912d81a0822da1⟩,
  ⟨(2472, 26947, 0), 18, 0xc0688c22288d34170099a7⟩,
  ⟨(2852, 25806, 2), 18, 0xc550cc222e0a091614c090⟩,
  ⟨(2852, 25806, 7), 18, 0xc5388c55850d440286c0c1⟩,
  ⟨(2985, 38665, 3), 18, 0xc0688c23354d411a169a04⟩,
  ⟨(2985, 38665, 8), 18, 0xc080d634112d240870a1a1⟩,
  ⟨(3636, 33744, 3), 18, 0x70b40d12c27805b05c02b⟩,
  ⟨(3636, 33744, 11), 18, 0x472344d02c8d491a65c16d⟩,
  ⟨(4320, 8824, 9), 18, 0x10269525692046a4274c028⟩,
  ⟨(4320, 8824, 10), 18, 0x10269525692046a206690ca⟩,
]

private theorem ahPrefixRepairWords1_checked :
    ahPrefixRepairWords1.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords2 : List CosetSolutionWord := [
  ⟨(4377, 9568, 4), 18, 0x102695250a1a43117039204⟩,
  ⟨(4377, 9568, 11), 18, 0x1028010268524304896ada9⟩,
  ⟨(4377, 33049, 11), 18, 0x102801024b6048182d30541⟩,
  ⟨(4377, 38665, 1), 18, 0x10338103405046920869c30⟩,
  ⟨(4377, 38665, 5), 18, 0x27591404402a22e0b22030⟩,
  ⟨(4377, 38665, 8), 18, 0x2759140440270988b6a430⟩,
  ⟨(4386, 19914, 3), 18, 0xc550cc0534c14282482601⟩,
  ⟨(4386, 19914, 6), 18, 0xc550cc03c16d3360432a01⟩,
  ⟨(4386, 19914, 9), 18, 0xc550cc03c0c45b60432a01⟩,
  ⟨(4410, 21291, 3), 18, 0xc550cc2684870a1a682da7⟩,
  ⟨(4410, 21996, 3), 18, 0xc0688c28054d3356d21824⟩,
  ⟨(4608, 25687, 0), 18, 0x103381034b4d00a02d58504⟩,
  ⟨(4988, 20572, 3), 18, 0xc080d653048d829a66c028⟩,
  ⟨(4988, 20572, 4), 18, 0xc080d655848d81c8b6c028⟩,
  ⟨(4988, 20572, 11), 18, 0xc080d6543541236086c028⟩,
  ⟨(4988, 26940, 0), 18, 0xc080d654410d43609699b0⟩,
]

private theorem ahPrefixRepairWords2_checked :
    ahPrefixRepairWords2.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords3 : List CosetSolutionWord := [
  ⟨(5171, 9336, 8), 18, 0x103381033048669a0609208⟩,
  ⟨(5171, 39793, 11), 18, 0xc5388c540488821a8091a6⟩,
  ⟨(5175, 9912, 3), 18, 0xc080d655b4f03912d3114d⟩,
  ⟨(5175, 34057, 3), 18, 0x10269525098282410d5408a⟩,
  ⟨(5191, 9504, 4), 18, 0x275914282e062288d30501⟩,
  ⟨(5191, 36356, 0), 18, 0xc5388c5819a6824280a888⟩,
  ⟨(5191, 36356, 3), 18, 0xc5388c5819a68242969da9⟩,
  ⟨(5191, 36356, 4), 18, 0xc5388c5819a682208829a9⟩,
  ⟨(5272, 8785, 5), 18, 0xc5388c5584d00a8870b570⟩,
  ⟨(5455, 39864, 9), 18, 0x103381034850d0a8870c12d⟩,
  ⟨(5608, 19241, 0), 18, 0x103381036a2086ac260a886⟩,
  ⟨(5608, 19241, 3), 18, 0x103381036a2086ac2b81e0b⟩,
  ⟨(5608, 19241, 6), 18, 0x103381036a208699a66aa0b⟩,
  ⟨(5608, 34105, 6), 18, 0x27491406a5a822890404c1⟩,
  ⟨(5887, 17574, 3), 18, 0xc0688c0540303410d4402a⟩,
  ⟨(5896, 17575, 3), 18, 0xc080d630b607490c15b4e4⟩,
]

private theorem ahPrefixRepairWords3_checked :
    ahPrefixRepairWords3.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords4 : List CosetSolutionWord := [
  ⟨(6607, 7608, 11), 18, 0xc080d65405a86a5b0385a1⟩,
  ⟨(6607, 7614, 0), 17, 0xa3c4ec5114f0b828189a5⟩,
  ⟨(6607, 7614, 3), 16, 0x79de4511818382b18a03⟩,
  ⟨(6607, 9913, 0), 18, 0xc550cc06850d4850482086⟩,
  ⟨(6607, 9913, 1), 18, 0xc550cc034026824880b570⟩,
  ⟨(6607, 9913, 2), 18, 0x1a4305a72c110434905c0cd⟩,
  ⟨(6607, 9913, 3), 18, 0x1a1591a72b52d411a1304d0⟩,
  ⟨(6607, 9913, 7), 18, 0xc550cc03402b225a90b570⟩,
  ⟨(6607, 9913, 8), 18, 0xc550cc06850d441248260b⟩,
  ⟨(6607, 9913, 10), 18, 0xc0688c082c2d405105b42b⟩,
  ⟨(6607, 37399, 0), 18, 0xc080d65440e16c0296c088⟩,
  ⟨(6616, 7609, 8), 18, 0xc080d65405a65412d8282d⟩,
  ⟨(6616, 7615, 3), 18, 0xc5388c3690d0491503b564⟩,
  ⟨(6616, 9336, 0), 18, 0xc080d630a5a68112d505a7⟩,
  ⟨(6616, 9336, 1), 18, 0xc080d630a02623510385a7⟩,
  ⟨(6616, 9336, 2), 18, 0xc0688c2685614342609c2a⟩,
]

private theorem ahPrefixRepairWords4_checked :
    ahPrefixRepairWords4.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords5 : List CosetSolutionWord := [
  ⟨(6616, 9336, 7), 18, 0xc0688c2684cd411ab0a887⟩,
  ⟨(6616, 9336, 8), 18, 0xc0688c268561491ab09c2a⟩,
  ⟨(6616, 9336, 10), 18, 0xc0688c2684cd4c0862282a⟩,
  ⟨(6616, 32262, 8), 18, 0xc0688c0511a68113049141⟩,
  ⟨(6948, 9609, 5), 18, 0x2a098101aca6684c182030⟩,
  ⟨(6959, 33892, 6), 18, 0x1028010269c905050d41121⟩,
  ⟨(6988, 39651, 7), 18, 0xc02288d118492342d58510⟩,
  ⟨(6988, 39651, 9), 18, 0xc550cc05856d81da681141⟩,
  ⟨(6993, 8890, 1), 18, 0x865054082da90b4f0404cd⟩,
  ⟨(6993, 8890, 4), 18, 0xc5388c5305302188d434d0⟩,
  ⟨(8056, 8137, 5), 18, 0x88505408220921c8d48561⟩,
  ⟨(8056, 26585, 0), 18, 0xc5388c381c866a1a96a088⟩,
  ⟨(8056, 26585, 3), 18, 0xc5388c381c8b0a5a80a1a9⟩,
  ⟨(8056, 26585, 5), 18, 0xc550cc069da75856d33601⟩,
  ⟨(8075, 30948, 5), 18, 0xc080d636a82d3c16d44029⟩,
  ⟨(8075, 40083, 4), 18, 0x1028010224029241214920a⟩,
]

private theorem ahPrefixRepairWords5_checked :
    ahPrefixRepairWords5.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords6 : List CosetSolutionWord := [
  ⟨(8147, 30420, 4), 18, 0x103515024410d3b5100aa04⟩,
  ⟨(8147, 30420, 6), 18, 0x880ac1012c460ac8d5848b⟩,
  ⟨(8151, 7804, 4), 18, 0x103381034850169db00a5a7⟩,
  ⟨(8399, 19636, 2), 18, 0x2759142699ab0a4896a429⟩,
  ⟨(8517, 9529, 8), 18, 0x275914082e0981da449121⟩,
  ⟨(8767, 8112, 4), 18, 0x88505428220921c8d48561⟩,
  ⟨(8795, 7683, 5), 18, 0x2458202580f0241613a486⟩,
  ⟨(8795, 7683, 9), 18, 0xc5388c53342d4112d4c130⟩,
  ⟨(8799, 35467, 5), 18, 0xc0688c0828303856458564⟩,
  ⟨(8871, 34444, 5), 18, 0xc5388c350530240e433510⟩,
  ⟨(8871, 35851, 4), 18, 0xc0688c03b4874c16d22e01⟩,
  ⟨(9148, 7251, 4), 18, 0xc0688c23052d485614c0e4⟩,
  ⟨(9148, 18939, 1), 18, 0x2759140699ab0a4896a429⟩,
  ⟨(10927, 14983, 11), 18, 0xc0688c221c30334c481827⟩,
  ⟨(10927, 22488, 11), 18, 0x1026952509c900982b82030⟩,
  ⟨(10927, 22494, 3), 18, 0xc5388c30a08d329ab69204⟩,
]

private theorem ahPrefixRepairWords6_checked :
    ahPrefixRepairWords6.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords7 : List CosetSolutionWord := [
  ⟨(10927, 39793, 0), 18, 0xc0688c26856d0ac86090e1⟩,
  ⟨(10927, 39793, 1), 18, 0xc550cc049101218886ac30⟩,
  ⟨(10927, 39793, 2), 18, 0x10280100805105b4882282a⟩,
  ⟨(10927, 39793, 7), 18, 0x1026952509828240cd38607⟩,
  ⟨(10927, 39793, 10), 18, 0x102695250ae09240cd511aa⟩,
  ⟨(10927, 39793, 11), 18, 0xc550cc04352122da809830⟩,
  ⟨(10936, 14358, 0), 18, 0xc080d656c0cd21da853488⟩,
  ⟨(10936, 22489, 8), 18, 0xc080d630ac30504cd0b608⟩,
  ⟨(10936, 22495, 0), 15, 0x448c5054f3b82b281a3⟩,
  ⟨(10936, 22495, 3), 16, 0x7b4312288e3b829281a5⟩,
  ⟨(10936, 34056, 0), 18, 0xc0688c04c0245b42a6860b⟩,
  ⟨(10936, 34056, 1), 18, 0x103515024342922e0b0c12d⟩,
  ⟨(10936, 34056, 2), 18, 0xc0688c0411b03342a6860b⟩,
  ⟨(10936, 34056, 3), 18, 0x201492071c170312014050d⟩,
  ⟨(10936, 34056, 7), 18, 0xc080d65434e12360909208⟩,
  ⟨(10936, 34056, 10), 18, 0x204406071b4cd3408d4b510⟩,
]

private theorem ahPrefixRepairWords7_checked :
    ahPrefixRepairWords7.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWordsPart0 : List CosetSolutionWord :=
  ahPrefixRepairWords0 ++
  ahPrefixRepairWords1 ++
  ahPrefixRepairWords2 ++
  ahPrefixRepairWords3 ++
  ahPrefixRepairWords4 ++
  ahPrefixRepairWords5 ++
  ahPrefixRepairWords6 ++
  ahPrefixRepairWords7

theorem ahPrefixRepairWordsPart0_checked : ahPrefixRepairWordsPart0.all (CosetSolutionWord.check [7, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, ahPrefixRepairWordsPart0,
    ahPrefixRepairWords0_checked,
    ahPrefixRepairWords1_checked,
    ahPrefixRepairWords2_checked,
    ahPrefixRepairWords3_checked,
    ahPrefixRepairWords4_checked,
    ahPrefixRepairWords5_checked,
    ahPrefixRepairWords6_checked,
    ahPrefixRepairWords7_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
