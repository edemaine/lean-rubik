module

public import Rubik.OddHTMRoutedMDMLMLayer15

/-! Check and reuse the saved radius-fifteen rows that cover all outer-edge columns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mdmlmFullAnchors15 : Vector (Fin 40320) 244 := #v[
  11, 25, 32, 33, 41, 43, 61, 70, 82, 129, 146, 149, 161, 184, 202, 299,
  308, 333, 343, 344, 352, 356, 386, 387, 470, 471, 752, 754, 756, 757, 789, 803,
  815, 848, 871, 873, 874, 878, 880, 884, 896, 903, 918, 927, 929, 932, 950, 952,
  959, 983, 999, 1004, 1015, 1039, 1048, 1049, 1067, 1089, 1093, 1099, 1111, 1117, 1135, 1138,
  1140, 1142, 1162, 1163, 1164, 1182, 1193, 1197, 1225, 1245, 1259, 1267, 1279, 1281, 1282, 1303,
  1304, 1312, 1316, 1318, 1353, 1355, 1358, 1363, 1374, 1375, 1383, 1384, 1385, 1389, 1406, 1411,
  1414, 1431, 1436, 1437, 1457, 1467, 1487, 1495, 1509, 1815, 1820, 1837, 1845, 1885, 1886, 1894,
  1931, 1945, 1951, 1966, 1987, 1990, 2002, 2003, 2015, 2025, 2039, 2067, 2069, 2070, 2074, 2103,
  2121, 2143, 2156, 2158, 2243, 2252, 2357, 2361, 2373, 2588, 2593, 2614, 2699, 2721, 2723, 2747,
  2996, 3020, 3043, 3378, 3387, 3388, 3389, 3452, 3507, 3509, 3569, 3766, 3767, 3978, 5189, 5229,
  5333, 5337, 5359, 5368, 5385, 5800, 5824, 5865, 5915, 5919, 5921, 5939, 6040, 6075, 6083, 6095,
  6105, 6113, 6117, 6155, 6202, 6211, 6229, 6239, 6273, 6286, 6305, 6307, 6401, 6405, 6416, 6417,
  6422, 6446, 6620, 6773, 6781, 6797, 6814, 6923, 6929, 6932, 6987, 7007, 7019, 7115, 7121, 7124,
  7136, 7160, 7169, 7384, 7397, 7408, 7412, 7436, 7628, 7647, 7653, 7675, 7729, 7737, 7751, 7772,
  7868, 7882, 7888, 7907, 7913, 8818, 8819, 8946, 9035, 9066, 9286, 9655, 9657, 9747, 11685, 11733,
  12690, 13986, 14309, 17731]

private theorem mdmlmFullAnchors15_checked :
    (List.finRange 244).all (fun i =>
      (mdmlmPhaseLayer15 (mdmlmFullAnchors15.get i)).1 == rawFullColumns) = true := by
  decide +kernel

theorem mdmlmFullAnchors15_full (i : Fin 244) :
    (mdmlmPhaseLayer15 (mdmlmFullAnchors15.get i)).1 = rawFullColumns :=
  beq_iff_eq.mp (List.all_eq_true.mp mdmlmFullAnchors15_checked i (List.mem_finRange i))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
