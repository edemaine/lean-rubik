module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart340
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart341
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart342
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart343
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart344
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart345
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart346
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart347
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart348
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart349
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle34 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1360, ahnhnaColumnBlock1361, ahnhnaColumnBlock1362, ahnhnaColumnBlock1363,
  ahnhnaColumnBlock1364, ahnhnaColumnBlock1365, ahnhnaColumnBlock1366, ahnhnaColumnBlock1367,
  ahnhnaColumnBlock1368, ahnhnaColumnBlock1369, ahnhnaColumnBlock1370, ahnhnaColumnBlock1371,
  ahnhnaColumnBlock1372, ahnhnaColumnBlock1373, ahnhnaColumnBlock1374, ahnhnaColumnBlock1375,
  ahnhnaColumnBlock1376, ahnhnaColumnBlock1377, ahnhnaColumnBlock1378, ahnhnaColumnBlock1379,
  ahnhnaColumnBlock1380, ahnhnaColumnBlock1381, ahnhnaColumnBlock1382, ahnhnaColumnBlock1383,
  ahnhnaColumnBlock1384, ahnhnaColumnBlock1385, ahnhnaColumnBlock1386, ahnhnaColumnBlock1387,
  ahnhnaColumnBlock1388, ahnhnaColumnBlock1389, ahnhnaColumnBlock1390, ahnhnaColumnBlock1391,
  ahnhnaColumnBlock1392, ahnhnaColumnBlock1393, ahnhnaColumnBlock1394, ahnhnaColumnBlock1395,
  ahnhnaColumnBlock1396, ahnhnaColumnBlock1397, ahnhnaColumnBlock1398, ahnhnaColumnBlock1399
], rfl⟩

theorem ahnhnaColumnBundle34_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1360 + i.val)) (ahnhnaColumnBundle34.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1360_checked
  · exact ahnhnaColumnBlock1361_checked
  · exact ahnhnaColumnBlock1362_checked
  · exact ahnhnaColumnBlock1363_checked
  · exact ahnhnaColumnBlock1364_checked
  · exact ahnhnaColumnBlock1365_checked
  · exact ahnhnaColumnBlock1366_checked
  · exact ahnhnaColumnBlock1367_checked
  · exact ahnhnaColumnBlock1368_checked
  · exact ahnhnaColumnBlock1369_checked
  · exact ahnhnaColumnBlock1370_checked
  · exact ahnhnaColumnBlock1371_checked
  · exact ahnhnaColumnBlock1372_checked
  · exact ahnhnaColumnBlock1373_checked
  · exact ahnhnaColumnBlock1374_checked
  · exact ahnhnaColumnBlock1375_checked
  · exact ahnhnaColumnBlock1376_checked
  · exact ahnhnaColumnBlock1377_checked
  · exact ahnhnaColumnBlock1378_checked
  · exact ahnhnaColumnBlock1379_checked
  · exact ahnhnaColumnBlock1380_checked
  · exact ahnhnaColumnBlock1381_checked
  · exact ahnhnaColumnBlock1382_checked
  · exact ahnhnaColumnBlock1383_checked
  · exact ahnhnaColumnBlock1384_checked
  · exact ahnhnaColumnBlock1385_checked
  · exact ahnhnaColumnBlock1386_checked
  · exact ahnhnaColumnBlock1387_checked
  · exact ahnhnaColumnBlock1388_checked
  · exact ahnhnaColumnBlock1389_checked
  · exact ahnhnaColumnBlock1390_checked
  · exact ahnhnaColumnBlock1391_checked
  · exact ahnhnaColumnBlock1392_checked
  · exact ahnhnaColumnBlock1393_checked
  · exact ahnhnaColumnBlock1394_checked
  · exact ahnhnaColumnBlock1395_checked
  · exact ahnhnaColumnBlock1396_checked
  · exact ahnhnaColumnBlock1397_checked
  · exact ahnhnaColumnBlock1398_checked
  · exact ahnhnaColumnBlock1399_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
