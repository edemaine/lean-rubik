module

public import Rubik.OddHTMKernelDepthFourADMFastCover
public import Rubik.OddHTMKernelDepthFourADMRepairData
public import Rubik.OddHTMRoutedPhase17ColumnLayer16
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768
set_option maxHeartbeats 0

set_option Elab.async false

def depthFourADMColumnBlock628 : ADMColumnBlock := #v[
  [⟨0, 40192, 14, true, 5877⟩],
  [⟨0, 40193, 14, true, 6117⟩],
  [⟨3, 6613, 3, true, 851⟩, ⟨5, 10928, 9, true, 851⟩],
  [⟨4, 22707, 9, true, 6235⟩],
  [⟨0, 40196, 0, true, 6884⟩],
  [⟨2, 37293, 2, true, 6635⟩, ⟨1, 10936, 11, false, 6616⟩],
  [⟨0, 40198, 7, false, 5441⟩],
  [⟨2, 37295, 8, true, 6279⟩, ⟨4, 22708, 5, true, 1947⟩],
  [⟨0, 40200, 8, true, 32⟩],
  [⟨4, 22581, 1, false, 953⟩, ⟨3, 6553, 8, false, 154⟩],
  [⟨0, 40202, 8, true, 752⟩],
  [⟨0, 40203, 1, false, 878⟩],
  [⟨0, 40204, 1, false, 876⟩],
  [⟨3, 6557, 8, true, 1438⟩, ⟨5, 10870, 5, true, 901⟩],
  [⟨2, 36822, 7, true, 350⟩, ⟨4, 22577, 1, false, 957⟩],
  [⟨0, 40207, 1, false, 871⟩],
  [⟨3, 6560, 7, false, 2035⟩, ⟨5, 10861, 5, false, 5827⟩],
  [⟨7, 6540, 6, false, 1428⟩],
  [⟨0, 40210, 1, false, 883⟩],
  [⟨0, 40211, 1, false, 875⟩],
  [⟨0, 40212, 1, false, 868⟩],
  [⟨4, 22568, 6, false, 347⟩],
  [⟨0, 40214, 1, false, 867⟩],
  [⟨0, 40215, 1, false, 879⟩],
  [⟨0, 40216, 1, false, 880⟩],
  [⟨3, 6569, 13, true, 2009⟩, ⟨5, 10854, 9, false, 147⟩],
  [⟨0, 40218, 1, false, 882⟩],
  [⟨0, 40219, 1, false, 874⟩],
  [⟨0, 40220, 1, false, 884⟩],
  [⟨4, 22561, 1, false, 942⟩, ⟨3, 6573, 7, false, 1979⟩],
  [⟨7, 6533, 7, false, 1221⟩, ⟨2, 36838, 7, true, 351⟩],
  [⟨0, 40223, 1, false, 873⟩],
  [⟨5, 10905, 0, true, 5855⟩],
  [⟨0, 40225, 12, false, 3387⟩],
  [⟨0, 40226, 0, true, 6386⟩],
  [⟨0, 40227, 0, true, 6269⟩],
  [⟨0, 40228, 5, false, 1843⟩],
  [⟨0, 40229, 9, false, 6147⟩],
  [⟨4, 22673, 6, true, 6063⟩, ⟨2, 36754, 14, true, 449⟩],
  [⟨3, 6513, 13, true, 1871⟩],
  [⟨0, 40232, 8, false, 6446⟩],
  [⟨0, 40233, 8, false, 6359⟩],
  [⟨0, 40234, 5, false, 3047⟩],
  [⟨5, 10910, 6, true, 5344⟩],
  [⟨3, 6504, 9, true, 37⟩, ⟨4, 22665, 8, false, 6455⟩],
  [⟨0, 40237, 3, false, 2025⟩],
  [⟨0, 40238, 0, true, 6416⟩],
  [⟨6, 21703, 13, true, 2071⟩, ⟨3, 6507, 13, true, 2014⟩],
  [⟨0, 40240, 0, true, 6208⟩],
  [⟨0, 40241, 0, true, 6237⟩],
  [⟨1, 10843, 3, false, 922⟩],
  [⟨0, 40243, 12, false, 3405⟩],
  [⟨3, 6527, 13, true, 2145⟩],
  [⟨6, 21715, 7, false, 920⟩, ⟨7, 6581, 8, true, 958⟩],
  [⟨0, 40246, 14, true, 1197⟩],
  [⟨1, 10844, 0, true, 5876⟩, ⟨5, 10896, 8, true, 104⟩],
  [⟨0, 40248, 5, false, 2227⟩],
  [⟨0, 40249, 4, true, 3452⟩],
  [⟨0, 40250, 8, false, 1406⟩],
  [⟨4, 22651, 3, false, 1305⟩, ⟨6, 21690, 3, false, 1116⟩],
  [⟨3, 6533, 7, false, 1221⟩, ⟨4, 22655, 0, true, 6225⟩],
  [⟨0, 40253, 4, true, 3407⟩],
  [⟨0, 40254, 5, false, 2587⟩],
  [⟨0, 40255, 0, true, 6271⟩]
]

theorem depthFourADMColumnBlock628_checked :
    checkADMColumnBlock depthFourADMRecordedHoles phase17ColumnLayer16
      628 depthFourADMColumnBlock628 = true := by
  exact checkADMColumnBlock_of_fast (by decide +kernel)

def depthFourADMColumnBlock629 : ADMColumnBlock := #v[
  [⟨3, 6540, 6, false, 1428⟩],
  [⟨7, 6560, 7, false, 2035⟩, ⟨0, 40257, 0, true, 6287⟩],
  [⟨2, 36786, 14, false, 147⟩, ⟨4, 22646, 9, false, 1113⟩],
  [⟨0, 40259, 0, true, 6159⟩],
  [⟨2, 36784, 7, false, 1821⟩, ⟨4, 22641, 0, true, 6431⟩],
  [⟨0, 40261, 0, true, 6307⟩],
  [⟨0, 40262, 0, true, 6440⟩, ⟨7, 6569, 13, true, 2009⟩],
  [⟨0, 40263, 6, false, 6347⟩],
  [⟨0, 40264, 6, false, 6232⟩],
  [⟨0, 40265, 0, true, 6213⟩],
  [⟨0, 40266, 5, false, 1027⟩],
  [⟨0, 40267, 0, true, 6061⟩, ⟨6, 21687, 13, true, 2127⟩],
  [⟨0, 40268, 0, true, 6092⟩],
  [⟨0, 40269, 6, false, 6113⟩],
  [⟨3, 6551, 7, false, 1269⟩, ⟨5, 10876, 8, true, 2048⟩],
  [⟨7, 6557, 8, true, 1438⟩, ⟨0, 40271, 0, true, 6081⟩],
  [⟨0, 40272, 3, true, 454⟩],
  [⟨0, 40273, 3, true, 455⟩],
  [⟨2, 36797, 8, true, 1366⟩, ⟨4, 22626, 5, true, 1261⟩],
  [⟨0, 40275, 8, true, 2073⟩],
  [⟨0, 40276, 8, true, 2072⟩],
  [⟨0, 40277, 8, true, 1353⟩],
  [⟨1, 10806, 9, false, 123⟩],
  [⟨0, 40279, 3, true, 5495⟩],
  [⟨0, 40280, 0, true, 6422⟩],
  [⟨0, 40281, 3, true, 6215⟩],
  [⟨0, 40282, 0, true, 6214⟩],
  [⟨4, 22623, 6, false, 6227⟩, ⟨0, 40283, 0, true, 6231⟩],
  [⟨0, 40284, 3, true, 1894⟩],
  [⟨0, 40285, 3, true, 1175⟩],
  [⟨1, 10814, 6, true, 304⟩],
  [⟨4, 22619, 0, true, 6279⟩, ⟨2, 36814, 13, true, 1947⟩],
  [⟨0, 40288, 0, true, 6160⟩],
  [⟨0, 40289, 0, true, 6165⟩],
  [⟨2, 36805, 7, false, 1160⟩],
  [⟨2, 36804, 7, false, 1884⟩],
  [⟨0, 40292, 0, true, 6068⟩],
  [⟨1, 10821, 1, false, 857⟩],
  [⟨0, 40294, 0, true, 6082⟩],
  [⟨0, 40295, 0, true, 6105⟩],
  [⟨0, 40296, 8, true, 33⟩],
  [⟨0, 40297, 8, true, 153⟩, ⟨1, 10896, 8, true, 104⟩],
  [⟨3, 6581, 8, true, 958⟩, ⟨5, 10846, 5, true, 1141⟩],
  [⟨6, 21619, 3, false, 900⟩],
  [⟨0, 40300, 8, true, 1473⟩],
  [⟨0, 40301, 8, true, 873⟩],
  [⟨0, 40302, 5, false, 3023⟩],
  [⟨0, 40303, 8, true, 5193⟩],
  [⟨2, 36728, 13, false, 1813⟩],
  [⟨0, 40305, 1, false, 5927⟩],
  [⟨0, 40306, 5, false, 911⟩],
  [⟨0, 40307, 1, false, 5915⟩],
  [⟨1, 10915, 3, true, 2014⟩, ⟨3, 6595, 7, false, 2000⟩],
  [⟨0, 40309, 3, true, 1151⟩],
  [⟨0, 40310, 8, true, 5793⟩],
  [⟨0, 40311, 1, false, 5919⟩],
  [⟨1, 10917, 0, true, 5801⟩],
  [⟨0, 40313, 1, false, 5925⟩, ⟨2, 36737, 13, false, 1821⟩],
  [⟨0, 40314, 5, false, 1103⟩, ⟨1, 10909, 3, true, 1294⟩],
  [⟨0, 40315, 3, true, 1871⟩],
  [⟨0, 40316, 1, false, 5924⟩],
  [⟨0, 40317, 1, false, 5921⟩],
  [⟨0, 40318, 5, false, 1871⟩],
  [⟨1, 10910, 6, true, 5344⟩]
]

theorem depthFourADMColumnBlock629_checked :
    checkADMColumnBlock depthFourADMRecordedHoles phase17ColumnLayer16
      629 depthFourADMColumnBlock629 = true := by
  exact checkADMColumnBlock_of_fast (by decide +kernel)


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
