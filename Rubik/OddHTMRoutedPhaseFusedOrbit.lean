module

public import Rubik.OddHTMRoutedPhaseFusedOrbitPart0
public import Rubik.OddHTMRoutedPhaseFusedOrbitPart1
public import Rubik.OddHTMRoutedPhaseFusedOrbitPart2
public import Rubik.OddHTMRoutedPhaseFusedOrbitPart3
public import Rubik.OddHTMRoutedPhaseFusedOrbitPart4
public import Rubik.OddHTMRoutedPhaseFusedOrbitPart5
public import Rubik.OddHTMRoutedPhaseFusedOrbitPart6
public import Rubik.OddHTMRoutedPhaseFusedOrbitPart7
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def phaseFusedOrbitRoute (a : Fin 16) (invert : Bool) : RawColumnRoute :=
  if invert then
    (#v[phaseFusedOrbitRoute16, phaseFusedOrbitRoute17, phaseFusedOrbitRoute18, phaseFusedOrbitRoute19, phaseFusedOrbitRoute20, phaseFusedOrbitRoute21, phaseFusedOrbitRoute22, phaseFusedOrbitRoute23, phaseFusedOrbitRoute24, phaseFusedOrbitRoute25, phaseFusedOrbitRoute26, phaseFusedOrbitRoute27, phaseFusedOrbitRoute28, phaseFusedOrbitRoute29, phaseFusedOrbitRoute30, phaseFusedOrbitRoute31])[a.val]
  else
    (#v[phaseFusedOrbitRoute0, phaseFusedOrbitRoute1, phaseFusedOrbitRoute2, phaseFusedOrbitRoute3, phaseFusedOrbitRoute4, phaseFusedOrbitRoute5, phaseFusedOrbitRoute6, phaseFusedOrbitRoute7, phaseFusedOrbitRoute8, phaseFusedOrbitRoute9, phaseFusedOrbitRoute10, phaseFusedOrbitRoute11, phaseFusedOrbitRoute12, phaseFusedOrbitRoute13, phaseFusedOrbitRoute14, phaseFusedOrbitRoute15])[a.val]

theorem phaseFusedOrbitRoute_valid (a : Fin 16) (invert : Bool) :
    (phaseFusedOrbitRoute a invert).Valid (orbitRawEdgePull a invert) := by
  cases invert <;> fin_cases a
  · exact phaseFusedOrbitRoute0_valid
  · exact phaseFusedOrbitRoute1_valid
  · exact phaseFusedOrbitRoute2_valid
  · exact phaseFusedOrbitRoute3_valid
  · exact phaseFusedOrbitRoute4_valid
  · exact phaseFusedOrbitRoute5_valid
  · exact phaseFusedOrbitRoute6_valid
  · exact phaseFusedOrbitRoute7_valid
  · exact phaseFusedOrbitRoute8_valid
  · exact phaseFusedOrbitRoute9_valid
  · exact phaseFusedOrbitRoute10_valid
  · exact phaseFusedOrbitRoute11_valid
  · exact phaseFusedOrbitRoute12_valid
  · exact phaseFusedOrbitRoute13_valid
  · exact phaseFusedOrbitRoute14_valid
  · exact phaseFusedOrbitRoute15_valid
  · exact phaseFusedOrbitRoute16_valid
  · exact phaseFusedOrbitRoute17_valid
  · exact phaseFusedOrbitRoute18_valid
  · exact phaseFusedOrbitRoute19_valid
  · exact phaseFusedOrbitRoute20_valid
  · exact phaseFusedOrbitRoute21_valid
  · exact phaseFusedOrbitRoute22_valid
  · exact phaseFusedOrbitRoute23_valid
  · exact phaseFusedOrbitRoute24_valid
  · exact phaseFusedOrbitRoute25_valid
  · exact phaseFusedOrbitRoute26_valid
  · exact phaseFusedOrbitRoute27_valid
  · exact phaseFusedOrbitRoute28_valid
  · exact phaseFusedOrbitRoute29_valid
  · exact phaseFusedOrbitRoute30_valid
  · exact phaseFusedOrbitRoute31_valid

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
