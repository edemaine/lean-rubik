module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords11_76 : List CosetSolutionWord := [
  ⟨(25080, 25930, 8), 11, 0x34903b52133501⟩,
  ⟨(25122, 26211, 1), 11, 0x18902356d0a427⟩,
  ⟨(25122, 26211, 11), 11, 0x1890234c46a027⟩,
  ⟨(25146, 26890, 2), 11, 0x35413050d4342a⟩,
  ⟨(25146, 26890, 3), 11, 0x35415c1014b42a⟩,
  ⟨(25146, 26890, 9), 11, 0x34e43111044087⟩,
  ⟨(25210, 11728, 5), 11, 0x24304c121229a1⟩,
  ⟨(25210, 11728, 9), 11, 0x22044352121da1⟩,
  ⟨(25222, 14782, 1), 11, 0x36013410d81121⟩,
  ⟨(25222, 39370, 1), 11, 0x4d00c02b0b504⟩,
  ⟨(25222, 39370, 9), 11, 0x5648120b80524⟩,
  ⟨(25230, 31579, 10), 11, 0x342a22da60adaa⟩,
  ⟨(25230, 34521, 11), 11, 0x3427219a682e0a⟩,
  ⟨(25230, 37327, 3), 11, 0x34ed3c02b221a6⟩,
  ⟨(25230, 37327, 11), 11, 0x35505402b221a6⟩,
  ⟨(25269, 31843, 4), 11, 0x2a0b0ada46916d⟩,
  ⟨(25269, 31843, 6), 11, 0x1da682c2d0b4cd⟩,
  ⟨(25269, 31843, 11), 11, 0x1da6819a46916d⟩,
  ⟨(25351, 28083, 2), 11, 0x29a44b6015b530⟩,
  ⟨(25411, 21649, 10), 11, 0x1a07240cd810c1⟩,
  ⟨(25452, 36586, 3), 11, 0x11a782e092248d⟩,
  ⟨(25452, 36586, 7), 11, 0x11a7818282248d⟩,
  ⟨(25452, 36586, 9), 11, 0x11aa6ada88208d⟩,
  ⟨(25452, 36586, 10), 11, 0x11a7818298208d⟩,
  ⟨(25515, 26031, 6), 11, 0x202b2203032c27⟩
]

private theorem aPrefixWords11_76_checked : aPrefixWords11_76.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_76_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_76 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_76_checked c

def aPrefixWords11_77 : List CosetSolutionWord := [
  ⟨(25566, 11136, 4), 11, 0x50d0b4903a5a8⟩,
  ⟨(25566, 11136, 9), 11, 0x50d0b4905c0ca⟩,
  ⟨(25566, 24918, 0), 11, 0x2c2b6982d585ab⟩,
  ⟨(25566, 24918, 4), 11, 0x2c2622c2d585ab⟩,
  ⟨(25566, 24918, 10), 11, 0x19ab22c2d585ab⟩,
  ⟨(25566, 25702, 2), 11, 0x40874860b09208⟩,
  ⟨(25566, 25702, 3), 10, 0x204591a66c089⟩,
  ⟨(25566, 25702, 4), 11, 0x408b234e909208⟩,
  ⟨(25566, 25702, 9), 11, 0x408b23561234ca⟩,
  ⟨(25666, 14175, 9), 11, 0x6045b50d5c144⟩,
  ⟨(25670, 10035, 0), 11, 0x116d0ac8822890⟩,
  ⟨(25682, 242, 5), 11, 0x40882356453486⟩,
  ⟨(25682, 242, 6), 11, 0x4088234d05120b⟩,
  ⟨(25682, 242, 7), 11, 0x4089811705120b⟩,
  ⟨(25682, 9952, 2), 11, 0x4c46a08a0b60b⟩,
  ⟨(25682, 9952, 7), 11, 0x4c46a4246a9a6⟩,
  ⟨(25682, 16330, 9), 11, 0x360159104591a1⟩,
  ⟨(25682, 21068, 1), 11, 0x348681c905c028⟩,
  ⟨(25682, 21068, 6), 11, 0x3488240c169c2b⟩,
  ⟨(25682, 21068, 9), 11, 0x3601434e46a489⟩,
  ⟨(25682, 22466, 7), 11, 0x4cd090eb0b4eb⟩,
  ⟨(25682, 22466, 9), 11, 0x56142c2444028⟩,
  ⟨(25682, 22466, 10), 11, 0x4cd2192d4c028⟩,
  ⟨(25692, 26817, 10), 11, 0x6014c1248242d⟩,
  ⟨(25698, 20397, 3), 11, 0x4cd090ca22c90⟩,
  ⟨(25698, 20397, 5), 11, 0x4e92360869890⟩,
  ⟨(25698, 20397, 6), 11, 0x5616c11042890⟩,
  ⟨(25698, 20397, 8), 11, 0x50a8048822c90⟩,
  ⟨(25714, 37698, 8), 11, 0x50a2360981a04⟩,
  ⟨(25714, 37698, 11), 11, 0x4c16c0eb81a04⟩
]

private theorem aPrefixWords11_77_checked : aPrefixWords11_77.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_77_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_77 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_77_checked c

def aPrefixWords11_78 : List CosetSolutionWord := [
  ⟨(25718, 25456, 3), 11, 0x41705920b69db0⟩,
  ⟨(25718, 25456, 6), 11, 0x417034026829b0⟩,
  ⟨(25718, 25456, 7), 11, 0x40c1305ab829b0⟩,
  ⟨(25832, 3130, 5), 11, 0x40265048d2208b⟩,
  ⟨(25832, 3130, 6), 11, 0x1164824900a88b⟩,
  ⟨(25832, 3130, 8), 10, 0x2014b6016a48b⟩,
  ⟨(25832, 18407, 2), 11, 0x34e4311104402a⟩,
  ⟨(25832, 18407, 5), 11, 0x36082202921a08⟩,
  ⟨(25832, 18407, 8), 11, 0x34e45b5044c02a⟩,
  ⟨(25880, 14745, 0), 11, 0x11503ae096a1a4⟩,
  ⟨(25880, 14745, 1), 10, 0x8a820286a1a4⟩,
  ⟨(25880, 14745, 2), 11, 0x11504b5043ada4⟩,
  ⟨(25880, 14745, 4), 10, 0x876a6080a5a4⟩,
  ⟨(25880, 14745, 6), 11, 0x1da7218890a5a4⟩,
  ⟨(25880, 14745, 7), 11, 0x11503ae080a5a4⟩,
  ⟨(25880, 14745, 8), 10, 0x876a0890a5a4⟩,
  ⟨(25880, 14745, 9), 11, 0x10cb0a4890a5a4⟩,
  ⟨(25880, 14745, 10), 11, 0x10ed328286a1a4⟩,
  ⟨(25880, 14745, 11), 10, 0x876a6096a1a4⟩,
  ⟨(25886, 8074, 6), 11, 0x2e07685a90b56d⟩,
  ⟨(25886, 28234, 7), 11, 0x2e080c0e48050d⟩,
  ⟨(25909, 30080, 5), 11, 0x11300ac246aa08⟩,
  ⟨(25944, 15402, 6), 11, 0x28880b4300a08b⟩,
  ⟨(25944, 15402, 8), 11, 0x1c280b4900a5a6⟩,
  ⟨(25944, 15402, 9), 11, 0x1c29692016a1a6⟩,
  ⟨(25976, 33565, 8), 11, 0x19a143550411a1⟩,
  ⟨(25976, 33565, 11), 11, 0x19a1490e4491a1⟩,
  ⟨(25982, 8064, 3), 11, 0x41104120869db0⟩,
  ⟨(25982, 8064, 6), 11, 0x41104c029829b0⟩,
  ⟨(25982, 8064, 7), 11, 0x4121485a8829b0⟩,
  ⟨(25982, 8064, 11), 11, 0x412144029829b0⟩
]

private theorem aPrefixWords11_78_checked : aPrefixWords11_78.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_78_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_78 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_78_checked c

def aPrefixWords11_79 : List CosetSolutionWord := [
  ⟨(26036, 9920, 1), 11, 0x4c46c1646a886⟩,
  ⟨(26036, 9920, 2), 11, 0x56d0916d09e0b⟩,
  ⟨(26036, 9920, 9), 11, 0x56d090c46a886⟩,
  ⟨(26036, 9920, 10), 11, 0x4c46c0d022a0b⟩,
  ⟨(26047, 22569, 3), 11, 0x188a2260168570⟩,
  ⟨(26135, 13007, 4), 11, 0x2da46856182087⟩,
  ⟨(26151, 32828, 2), 11, 0x18303417021e01⟩,
  ⟨(26151, 32828, 3), 11, 0x1830590d021e01⟩,
  ⟨(26151, 32828, 11), 11, 0x2e045b56d0aa01⟩,
  ⟨(26217, 3422, 8), 11, 0x3490235704b48b⟩,
  ⟨(26217, 3422, 9), 11, 0x3490234c14348b⟩,
  ⟨(26220, 19639, 7), 11, 0x1c886c02d5c0d0⟩,
  ⟨(26241, 28238, 0), 11, 0x19a6804e123510⟩,
  ⟨(26241, 28238, 5), 11, 0x2c2b6914123510⟩,
  ⟨(26358, 14506, 4), 11, 0x504311a1699b0⟩,
  ⟨(26358, 14506, 11), 11, 0x530591a1699b0⟩,
  ⟨(26358, 18543, 4), 11, 0x5016c0c141201⟩,
  ⟨(26358, 18543, 11), 11, 0x52d0916141201⟩,
  ⟨(26358, 20449, 10), 11, 0x3601310ed099ab⟩,
  ⟨(26373, 15182, 4), 10, 0x280b60669161⟩,
  ⟨(26373, 18542, 4), 10, 0x280b6060a090⟩,
  ⟨(26373, 18542, 7), 11, 0x52d0910a82490⟩,
  ⟨(26428, 32437, 3), 11, 0x2da1585300b601⟩,
  ⟨(26428, 32437, 9), 11, 0x2da1305b00c10d⟩,
  ⟨(26428, 38528, 9), 11, 0x2c24691b05b50d⟩,
  ⟨(26428, 38542, 9), 11, 0x4860b6080ae04⟩,
  ⟨(26428, 38542, 10), 11, 0x48b804890ae04⟩
]

private theorem aPrefixWords11_79_checked : aPrefixWords11_79.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_79_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_79 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_79_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
