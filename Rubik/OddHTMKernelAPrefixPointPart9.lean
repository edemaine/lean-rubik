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

def aPrefixPointWords72 : List CosetSolutionWord := [
  ⟨(13714, 8409, 8), 17, 0x30a0540d0a2403030505⟩,
  ⟨(13714, 8409, 9), 17, 0x40608834862012068cc3⟩,
  ⟨(13714, 8409, 10), 17, 0x91a424515614816182c89⟩,
  ⟨(13720, 21281, 0), 17, 0x5691aa1446d2bca980541⟩,
  ⟨(13720, 21281, 1), 17, 0x55342330d4540127690e1⟩,
  ⟨(13724, 5160, 3), 17, 0x4c0a801c6601a09234e1⟩,
  ⟨(13724, 5160, 4), 17, 0x60c12130a071408d22c8a⟩,
  ⟨(13724, 5160, 6), 17, 0x224090404b029a14c086⟩,
  ⟨(13759, 13726, 1), 16, 0x242f4b52179d845c16e⟩,
  ⟨(13759, 13726, 2), 17, 0x351827128880156d390c4⟩,
  ⟨(13759, 13726, 7), 17, 0x351827128880151050524⟩,
  ⟨(13759, 13726, 8), 17, 0x2a8701a00a2b44782da9⟩,
  ⟨(13759, 13726, 10), 17, 0xa11522681702adb00a5a8⟩,
  ⟨(13759, 13726, 11), 17, 0xa11522681702adb00a029⟩,
  ⟨(13759, 20661, 2), 17, 0xd43404410cd0280a22488⟩,
  ⟨(13759, 20661, 4), 17, 0x1889a0794e5019a90a601⟩
]

private theorem aPrefixPointWords72_checked : aPrefixPointWords72.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords73 : List CosetSolutionWord := [
  ⟨(13759, 20661, 6), 17, 0x804914442f344d021826⟩,
  ⟨(13759, 20661, 8), 17, 0x3591433852311a0a810c4⟩,
  ⟨(13798, 21298, 0), 17, 0x70b4ad385aa2ac815c144⟩,
  ⟨(13798, 21298, 3), 17, 0xa0c0b0506072988133541⟩,
  ⟨(13798, 21298, 4), 17, 0x5b8914bce9811a45b531⟩,
  ⟨(13798, 21298, 6), 17, 0x4b488834868310c0bd6f⟩,
  ⟨(13798, 21298, 7), 17, 0x48609206068312c23ccf⟩,
  ⟨(13798, 21298, 8), 17, 0xa0c0b0506072ae0d5c0e1⟩,
  ⟨(13798, 21298, 11), 17, 0x70b4ad385aa29a0d334e4⟩,
  ⟨(13798, 21307, 0), 17, 0x248886134a929db0411ab⟩,
  ⟨(13798, 21307, 2), 17, 0xd3860a1a82d12e0d5b544⟩,
  ⟨(13798, 21307, 6), 17, 0x24ba0b7062889c24405a6⟩,
  ⟨(13798, 21307, 7), 17, 0xd3860a1a82d11881340e4⟩,
  ⟨(13798, 21307, 9), 17, 0x10505a719c3012c815b4e1⟩,
  ⟨(13798, 21988, 0), 17, 0x30089034661a9b0591a8⟩,
  ⟨(13798, 21988, 1), 17, 0xd5060729c2d0220d434e4⟩
]

private theorem aPrefixPointWords73_checked : aPrefixPointWords73.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords74 : List CosetSolutionWord := [
  ⟨(13798, 21988, 6), 17, 0x10385aa2a8300208143541⟩,
  ⟨(13798, 21988, 9), 17, 0x33208605eb7a824585a9⟩,
  ⟨(13798, 21988, 10), 17, 0xd5060729c2d024814c144⟩,
  ⟨(13798, 22007, 0), 17, 0xa0b46d505a71a081440e4⟩,
  ⟨(13798, 22007, 3), 17, 0x70c0703860a1a4814b4e1⟩,
  ⟨(13798, 22007, 5), 17, 0x24308f344ca811a4434cf⟩,
  ⟨(13798, 22007, 8), 17, 0xa0b46d505a71a60d4b544⟩,
  ⟨(13798, 22007, 9), 17, 0x23348b834898396e0c511⟩,
  ⟨(13798, 22007, 10), 17, 0x23060620609838ce24531⟩,
  ⟨(13798, 22007, 11), 17, 0x70c0703860a1a20d44141⟩,
  ⟨(13828, 8748, 0), 17, 0x1384c4341213b44614009⟩,
  ⟨(13828, 8748, 5), 17, 0x505ab82dc67122989e08⟩,
  ⟨(13828, 8748, 9), 17, 0x86ac290a08868d638150d⟩,
  ⟨(13828, 14275, 5), 17, 0xb834c1521a23920582e07⟩,
  ⟨(13828, 14275, 7), 17, 0xb684d068567208c26950d⟩,
  ⟨(13828, 14275, 8), 16, 0x4120b21a080acab11c08⟩
]

private theorem aPrefixPointWords74_checked : aPrefixPointWords74.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords75 : List CosetSolutionWord := [
  ⟨(13828, 14275, 9), 17, 0x4442e330ca68601440ce⟩,
  ⟨(13828, 14275, 11), 17, 0x15b4268342b39046134a8⟩,
  ⟨(14073, 21390, 1), 17, 0xa040061a84d19e0a09886⟩,
  ⟨(14073, 21390, 8), 16, 0x5020030d4268c8a6a60b⟩,
  ⟨(14073, 21390, 9), 16, 0x5020030d4268c8a6a086⟩,
  ⟨(14073, 21390, 11), 17, 0xa2c0ab0340d1402821c29⟩,
  ⟨(14073, 30501, 4), 17, 0x5388e448c4d1413039104⟩,
  ⟨(14073, 30501, 8), 17, 0x5388e448c4d14161540c4⟩,
  ⟨(14073, 30501, 9), 17, 0x5388e448c4d140cd50564⟩,
  ⟨(14073, 31336, 1), 17, 0x24848b034305154154067⟩,
  ⟨(14073, 31336, 4), 17, 0x25848b8a82d0b0243c02e⟩,
  ⟨(14073, 31336, 5), 17, 0x24360613430388e1540a7⟩,
  ⟨(14073, 31336, 6), 17, 0x243606034305154154067⟩,
  ⟨(14073, 31336, 8), 17, 0x25848b612043c48a6854c⟩,
  ⟨(14073, 31336, 9), 17, 0x24360609dca691e781c8c⟩,
  ⟨(14448, 29444, 0), 17, 0x24b95023da7091a70bd61⟩
]

private theorem aPrefixPointWords75_checked : aPrefixPointWords75.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords76 : List CosetSolutionWord := [
  ⟨(14448, 29444, 4), 17, 0x15c1055200d1aa0368521⟩,
  ⟨(14448, 29444, 9), 17, 0x2581443c0045348780921⟩,
  ⟨(14448, 33476, 0), 17, 0x1012c860a86d42da432825⟩,
  ⟨(14448, 33476, 1), 16, 0x6854581d65386026a869⟩,
  ⟨(14448, 33476, 3), 17, 0x24b8f00bdaa091aa23d61⟩,
  ⟨(14448, 33476, 6), 17, 0x2594e46819123a2438121⟩,
  ⟨(14448, 33476, 7), 17, 0xc040aa80a045308a2b568⟩,
  ⟨(14448, 33476, 8), 17, 0xc040aa80a045308a2ad01⟩,
  ⟨(14448, 33476, 9), 17, 0x7685a26ac07234672a9ab⟩,
  ⟨(14448, 33476, 10), 17, 0x2580e46942a6c02a81521⟩,
  ⟨(14448, 33476, 11), 17, 0xd0b4e26a4e5386026a869⟩,
  ⟨(14468, 1440, 0), 16, 0x3816339520689a1380ed⟩,
  ⟨(14468, 1440, 2), 17, 0x90286a124e481d43394e0⟩,
  ⟨(14468, 1440, 4), 17, 0x21c303a4902ac6d0204a⟩,
  ⟨(14468, 1440, 5), 17, 0xd3910d4116148a048284a⟩,
  ⟨(14468, 4392, 4), 17, 0x2405a18243040d6238123⟩
]

private theorem aPrefixPointWords76_checked : aPrefixPointWords76.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords77 : List CosetSolutionWord := [
  ⟨(14468, 4392, 6), 17, 0x44b4661a6053160181147⟩,
  ⟨(14468, 4392, 10), 17, 0x44b4661a6053160151da1⟩,
  ⟨(14468, 4392, 11), 17, 0x3534ab19ca90248d09150⟩,
  ⟨(14468, 13783, 0), 17, 0x91ac5050cd041510504c4⟩,
  ⟨(14468, 13783, 3), 16, 0x42da230545495402b470⟩,
  ⟨(14468, 13783, 5), 17, 0x85b40909c6619c43695b0⟩,
  ⟨(14468, 13783, 7), 17, 0x68153030a091a0886a430⟩,
  ⟨(14468, 13783, 11), 17, 0x10414c16896d5414430e05⟩,
  ⟨(14468, 33054, 1), 17, 0x2584ef5b0f02208a7222b⟩,
  ⟨(14468, 33054, 3), 17, 0x340c14c00929c6b0188b⟩,
  ⟨(14468, 38670, 1), 17, 0x93c12d098a68060550469⟩,
  ⟨(14468, 38670, 4), 17, 0x24c0e248ce1699aa29809⟩,
  ⟨(14468, 38670, 5), 17, 0x44b48b1b4480c02d34125⟩,
  ⟨(14468, 38670, 6), 17, 0x2590ec34541305a77a5cb⟩,
  ⟨(14468, 38670, 8), 17, 0x24c0e240d4d434272ac09⟩,
  ⟨(14468, 38670, 10), 17, 0xb8a1c22a1a11c1425384f⟩
]

private theorem aPrefixPointWords77_checked : aPrefixPointWords77.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords78 : List CosetSolutionWord := [
  ⟨(14468, 38670, 11), 17, 0x45a0092acab011a06c163⟩,
  ⟨(15120, 2527, 11), 17, 0xd38561218070b40710e0a⟩,
  ⟨(15120, 2536, 8), 17, 0xd3856122143534902a88d⟩,
  ⟨(15120, 4801, 3), 17, 0xd10e00581a70c12d53468⟩,
  ⟨(15120, 7609, 0), 17, 0x138504435613c00803446⟩,
  ⟨(15120, 7609, 8), 17, 0xd3916d818476860281c27⟩,
  ⟨(15120, 12625, 0), 17, 0x15920182c2a3046b1b408⟩,
  ⟨(15120, 12625, 1), 17, 0x1051121220ad3a88713427⟩,
  ⟨(15120, 12625, 2), 17, 0x70c070385a7018815914d⟩,
  ⟨(15120, 12625, 7), 17, 0x1050543534901ae0d3114d⟩,
  ⟨(15120, 12625, 8), 17, 0x10384cd82c0a691a022830⟩,
  ⟨(15120, 12625, 10), 17, 0xd39101224b03a88a1402a⟩,
  ⟨(15120, 12625, 11), 17, 0x10385612181009c2380607⟩,
  ⟨(15120, 22489, 11), 17, 0xd3850d8244a805a269c2a⟩,
  ⟨(15120, 25945, 0), 17, 0x103c08a118a14408622069⟩,
  ⟨(15140, 7608, 3), 17, 0x82182d204f06a06801c66⟩
]

private theorem aPrefixPointWords78_checked : aPrefixPointWords78.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords79 : List CosetSolutionWord := [
  ⟨(15140, 7608, 11), 17, 0xd390c122c0a811a569c8a⟩,
  ⟨(15140, 12624, 2), 17, 0xd3912d820703a8872b487⟩,
  ⟨(15140, 12624, 7), 17, 0x105110d8246d3a88a2c08a⟩,
  ⟨(15140, 12624, 8), 17, 0x10384cd82c0a680a72b48a⟩,
  ⟨(15140, 12624, 11), 17, 0x1038561218478060119c30⟩,
  ⟨(15140, 17640, 0), 17, 0x481130584f0698a611ca8⟩,
  ⟨(15140, 17640, 2), 17, 0xd504e23c08d1a60d404ed⟩,
  ⟨(15140, 17640, 4), 17, 0xd504e23c08d1a081484ed⟩,
  ⟨(15140, 17640, 5), 17, 0x103916d818ad3a8871c02a⟩,
  ⟨(15140, 17640, 6), 17, 0xd510cd82cb03a88a1b427⟩,
  ⟨(15140, 17640, 7), 17, 0xa24050391aa02081484ed⟩,
  ⟨(15140, 17640, 9), 17, 0xa24050391aa0260d404ed⟩,
  ⟨(15140, 17640, 11), 16, 0x69c29091003b42d1a830⟩,
  ⟨(15140, 22488, 3), 17, 0x100ada909e0d40d0038cc4⟩,
  ⟨(15140, 25944, 0), 17, 0xb29888240c11a00a240f0⟩,
  ⟨(15140, 27024, 3), 17, 0x4829a6220304104c1400e⟩
]

private theorem aPrefixPointWords79_checked : aPrefixPointWords79.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart9 : List CosetSolutionWord :=
  aPrefixPointWords72 ++
  aPrefixPointWords73 ++
  aPrefixPointWords74 ++
  aPrefixPointWords75 ++
  aPrefixPointWords76 ++
  aPrefixPointWords77 ++
  aPrefixPointWords78 ++
  aPrefixPointWords79

theorem aPrefixPointWordsPart9_checked : aPrefixPointWordsPart9.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart9,
    aPrefixPointWords72_checked,
    aPrefixPointWords73_checked,
    aPrefixPointWords74_checked,
    aPrefixPointWords75_checked,
    aPrefixPointWords76_checked,
    aPrefixPointWords77_checked,
    aPrefixPointWords78_checked,
    aPrefixPointWords79_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
