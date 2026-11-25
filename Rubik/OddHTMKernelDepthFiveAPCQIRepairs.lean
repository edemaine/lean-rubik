module

public import Rubik.OddHTMKernelDepthFiveAPCQIEntries
public import Rubik.OddHTMKernelCosetSolutionWords
public import Rubik.OddHTMKernelCosetExtension
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase0Part0
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase0Part1
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase0Part2
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase0Part3
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase1Part0
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase1Part1
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase1Part2
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase1Part3
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase2Part0
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase2Part1
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase2Part2
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase2Part3
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase3Part0
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase3Part1
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase3Part2
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase3Part3
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase4Part0
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase4Part1
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase4Part2
public import Rubik.OddHTMKernelDepthFiveAPCQIRepairCase4Part3
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-! Saved words for the 508 holes in each APCQI coset. -/

def depthFiveAPCQIHolePositions : List DensePhaseTwo := [
  (12, 12476, 10), (12, 19385, 10), (12, 27953, 3), (23, 32751, 4), (163, 32499, 5), (183, 31127, 0), (183, 31127, 5), (230, 12386, 5),
  (230, 14548, 0), (230, 14548, 2), (230, 14548, 4), (230, 14548, 5), (230, 14548, 6), (230, 14548, 8), (430, 13588, 4), (430, 27060, 4),
  (430, 27060, 9), (430, 40014, 4), (430, 40014, 8), (430, 40014, 9), (711, 12830, 7), (885, 13194, 3), (1116, 14349, 2), (1382, 15042, 6),
  (1447, 26050, 4), (1638, 25665, 0), (1638, 27274, 6), (2080, 6050, 8), (2900, 23436, 0), (2900, 23436, 4), (2999, 14590, 1), (2999, 14590, 6),
  (2999, 14590, 7), (2999, 14590, 8), (2999, 14605, 0), (2999, 23522, 10), (3056, 29999, 1), (3056, 29999, 10), (3070, 29998, 4), (3084, 25832, 8),
  (3084, 27267, 5), (3095, 24657, 2), (3095, 24657, 8), (3309, 23749, 5), (3309, 23749, 6), (3309, 29944, 4), (3309, 29944, 8), (3309, 29944, 9),
  (3633, 12416, 6), (3636, 8379, 4), (3636, 11855, 11), (3647, 37791, 0), (3780, 21696, 2), (3783, 4956, 9), (3783, 21036, 4), (4137, 16772, 11),
  (4211, 16227, 5), (4212, 20272, 1), (4212, 20272, 3), (4212, 20272, 5), (4212, 20272, 7), (4212, 20272, 11), (4215, 22318, 5), (4391, 23476, 3),
  (4391, 23476, 4), (4391, 23476, 10), (4519, 29998, 4), (4542, 21772, 11), (4557, 18155, 1), (4744, 8628, 4), (4806, 24963, 2), (5164, 16661, 1),
  (5164, 16661, 4), (5164, 16661, 7), (5164, 16661, 11), (5164, 31130, 2), (5164, 31130, 11), (5169, 27045, 7), (5169, 30191, 3), (5169, 40036, 1),
  (5283, 2225, 4), (5283, 5106, 4), (5384, 3960, 1), (5384, 3960, 5), (5384, 3960, 7), (5384, 3960, 8), (5384, 3960, 9), (5384, 3960, 11),
  (5643, 9289, 1), (5643, 9289, 4), (5650, 27074, 4), (6057, 7517, 5), (6057, 8386, 1), (6057, 8386, 5), (6099, 539, 2), (6106, 5320, 5),
  (6387, 4987, 2), (6818, 24735, 4), (6818, 24735, 7), (6862, 5500, 5), (6862, 5500, 11), (7086, 4491, 5), (7086, 17371, 6), (7086, 25274, 5),
  (7101, 29437, 1), (7101, 33067, 0), (7101, 33067, 5), (7101, 33067, 7), (7205, 19047, 5), (7205, 19047, 7), (7205, 32759, 4), (7213, 19220, 5),
  (7396, 1492, 0), (7401, 26126, 4), (7401, 36151, 4), (7610, 38622, 9), (7893, 8569, 6), (7899, 4150, 0), (7899, 4150, 1), (7899, 4150, 3),
  (7899, 4150, 4), (7899, 4150, 5), (7899, 4150, 6), (7899, 4150, 7), (7899, 9750, 10), (8148, 27314, 5), (8582, 14785, 5), (8595, 27953, 6),
  (8602, 1055, 7), (8602, 22968, 1), (8606, 31466, 2), (8788, 25708, 3), (8788, 25708, 4), (8805, 25300, 4), (9974, 10024, 6), (10100, 2834, 2),
  (10100, 11625, 5), (10100, 11625, 8), (10100, 22358, 0), (10141, 33680, 6), (10418, 3395, 8), (10418, 11296, 2), (10433, 5776, 2), (10433, 5776, 3),
  (10433, 5776, 9), (10433, 12075, 0), (10478, 9051, 3), (10478, 9051, 8), (10509, 37817, 7), (10721, 17991, 2), (10721, 19317, 3), (11046, 11311, 1),
  (11046, 36031, 11), (11048, 40149, 0), (11053, 12033, 0), (11053, 12033, 1), (11053, 12033, 6), (11061, 35931, 2), (11870, 18491, 11), (11956, 12220, 10),
  (11956, 16599, 10), (12127, 26782, 2), (12127, 26782, 7), (12280, 13019, 3), (12328, 11041, 1), (12328, 11682, 6), (12328, 12991, 4), (12328, 12991, 5),
  (12628, 13233, 4), (12628, 13233, 6), (13026, 10086, 7), (13026, 10086, 8), (13026, 38734, 7), (13056, 14642, 4), (13076, 14812, 6), (13076, 14812, 8),
  (13266, 13385, 3), (13266, 13385, 5), (13292, 30053, 2), (13679, 12642, 2), (13973, 721, 7), (13978, 11537, 1), (13978, 11537, 11), (13978, 15857, 1),
  (13999, 12006, 1), (14100, 13562, 7), (14100, 13834, 0), (14313, 10680, 2), (14313, 10680, 6), (14319, 11923, 1), (14481, 30231, 8), (14721, 38578, 0),
  (14746, 25038, 1), (15107, 24823, 0), (15337, 7395, 4), (15337, 35097, 5), (15492, 31135, 3), (15492, 31135, 10), (15673, 32486, 10), (15760, 26155, 4),
  (15760, 31202, 8), (15852, 6812, 2), (15852, 25536, 1), (15852, 25536, 11), (15863, 35105, 0), (15863, 35105, 6), (15863, 35105, 7), (15863, 35105, 8),
  (15863, 35105, 10), (15863, 35777, 4), (15863, 35777, 11), (15936, 34764, 8), (15936, 34764, 10), (15956, 32892, 8), (16066, 29215, 8), (16117, 18929, 1),
  (16117, 18929, 5), (16117, 18929, 7), (16117, 27161, 0), (16200, 25664, 10), (16371, 7956, 1), (16391, 35486, 1), (16391, 35486, 11), (16657, 34052, 8),
  (16680, 5329, 0), (16680, 30759, 2), (16680, 30759, 5), (16680, 30759, 6), (16680, 30759, 11), (17305, 8852, 6), (17401, 22538, 3), (17401, 22538, 9),
  (17401, 35739, 6), (17405, 23884, 5), (17405, 23884, 11), (17421, 39548, 0), (17817, 29339, 4), (17875, 12029, 8), (18142, 29908, 1), (18142, 29908, 6),
  (18186, 29631, 3), (18212, 21386, 10), (18365, 33385, 10), (18492, 33513, 9), (18525, 36166, 8), (18525, 37796, 8), (18901, 5774, 11), (18901, 10200, 7),
  (18901, 10200, 11), (19236, 4417, 10), (19336, 30307, 0), (19336, 30307, 5), (19336, 30307, 11), (19641, 26334, 5), (19641, 26334, 8), (19641, 26334, 9),
  (19641, 26334, 11), (19641, 38638, 6), (19759, 5897, 4), (19928, 26129, 4), (20023, 29692, 0), (20100, 9649, 1), (20219, 19001, 8), (20270, 6004, 1),
  (20270, 24243, 2), (20587, 28814, 9), (20587, 38991, 9), (20604, 1364, 8), (20663, 27866, 3), (20663, 27866, 6), (20663, 27866, 7), (21294, 17993, 11),
  (21396, 5378, 5), (21984, 21494, 6), (22087, 36377, 5), (22087, 36377, 11), (22087, 36495, 0), (22087, 36495, 1), (22137, 21078, 3), (22137, 21078, 11),
  (22280, 4034, 3), (22280, 27256, 0), (23124, 8235, 10), (23124, 8483, 10), (23124, 13418, 10), (23124, 13835, 3), (23124, 22167, 6), (23471, 4561, 5),
  (23628, 383, 6), (23664, 8437, 8), (23758, 18349, 6), (23819, 11673, 3), (23823, 14160, 6), (23823, 36253, 0), (23823, 36253, 6), (23823, 36253, 7),
  (23823, 36253, 11), (23870, 13927, 5), (24134, 21560, 1), (24139, 6213, 4), (24503, 7853, 11), (24559, 38629, 2), (24559, 38629, 9), (24568, 664, 0),
  (24568, 664, 1), (24568, 664, 5), (24582, 37805, 9), (24694, 18004, 4), (24887, 23055, 2), (25020, 9558, 6), (25020, 39359, 3), (25031, 24444, 9),
  (25087, 16458, 1), (25116, 7633, 1), (25116, 7633, 8), (25116, 19602, 11), (25161, 38511, 5), (25161, 38511, 10), (25195, 18986, 9), (25236, 7896, 0),
  (25236, 7896, 1), (25236, 7896, 2), (25236, 7896, 8), (25236, 7896, 11), (25333, 17734, 6), (25345, 5886, 1), (25780, 2771, 8), (25780, 10019, 6),
  (25780, 10019, 7), (25780, 14529, 8), (25780, 22810, 2), (25812, 9442, 8), (25812, 16353, 2), (25949, 32012, 0), (25957, 20301, 0), (26155, 23435, 0),
  (26155, 23435, 2), (26188, 18555, 5), (26341, 7488, 7), (26380, 35075, 7), (26429, 18467, 2), (26437, 38529, 1), (26591, 1733, 3), (26789, 1687, 2),
  (26789, 29152, 5), (26819, 32313, 1), (26819, 32313, 5), (26819, 32313, 9), (26956, 16073, 0), (27085, 32210, 4), (27389, 17844, 6), (27389, 19295, 3),
  (27389, 19295, 4), (27389, 19295, 7), (27389, 19295, 11), (27635, 19004, 11), (27639, 13928, 3), (27639, 18991, 4), (27821, 24035, 5), (27922, 10651, 1),
  (27922, 10651, 3), (28041, 404, 0), (28041, 404, 1), (28041, 8971, 4), (28041, 8971, 7), (28041, 8971, 9), (28129, 16160, 0), (28157, 33546, 2),
  (28418, 40285, 8), (28445, 31713, 1), (28445, 31713, 8), (28493, 33680, 8), (28564, 22558, 7), (28810, 31880, 1), (28810, 31880, 10), (28810, 32663, 1),
  (28810, 32663, 5), (28810, 32663, 7), (28810, 32663, 11), (28955, 31784, 10), (29000, 863, 0), (29266, 31878, 1), (29266, 31878, 7), (29385, 16175, 1),
  (29385, 16175, 6), (29436, 32151, 3), (29447, 15633, 1), (29447, 24262, 4), (30091, 19715, 7), (30091, 24474, 7), (30091, 24474, 8), (30457, 6973, 5),
  (30481, 24158, 9), (30677, 31713, 6), (31104, 22188, 0), (31297, 2560, 5), (31344, 24225, 9), (31344, 24230, 4), (31344, 24230, 10), (31344, 39267, 10),
  (31358, 20276, 11), (31497, 37656, 2), (31497, 37656, 3), (31497, 37656, 9), (31593, 38625, 1), (31593, 38625, 10), (31936, 1215, 0), (32273, 20670, 1),
  (32314, 26274, 4), (32555, 39739, 7), (32555, 39739, 8), (32555, 39739, 9), (32583, 5229, 11), (32583, 15956, 5), (32822, 30704, 2), (32822, 34310, 3),
  (32926, 28886, 3), (33245, 34497, 6), (33253, 34024, 0), (33253, 34024, 1), (33253, 34024, 2), (33253, 34024, 4), (33253, 34024, 11), (33468, 38817, 5),
  (33774, 3550, 1), (34058, 28256, 3), (34065, 2151, 2), (34113, 20287, 0), (34113, 21870, 1), (34145, 11545, 11), (34145, 23921, 1), (34145, 23921, 4),
  (34145, 23921, 9), (34202, 34281, 0), (34202, 34281, 1), (34202, 34281, 2), (34202, 34281, 5), (34204, 5407, 4), (34332, 28435, 11), (34712, 27474, 5),
  (34712, 27474, 6), (34712, 38260, 5), (34712, 38260, 7), (34712, 38260, 8), (34871, 16463, 10), (34905, 27748, 0), (34905, 27748, 7), (35024, 8030, 3),
  (35300, 32888, 9), (35808, 32400, 5), (36307, 492, 0), (36479, 5506, 6), (36505, 18991, 9), (36505, 19058, 2), (36505, 19058, 5), (36505, 31727, 0),
  (36595, 33764, 6), (36912, 2252, 10), (36950, 16126, 10), (37080, 10507, 7), (37080, 16119, 5), (37080, 16119, 10), (37080, 26229, 8), (37297, 31689, 0),
  (37297, 31689, 4), (37297, 31689, 7), (37297, 31689, 8), (37297, 31689, 10), (37337, 15982, 10), (37396, 26327, 0), (37396, 26327, 7), (37396, 26327, 8),
  (37396, 32229, 0), (37410, 26733, 9), (37410, 26733, 10), (37563, 19004, 4), (37723, 4448, 3), (37895, 2144, 3), (37895, 3487, 11), (37895, 14056, 2),
  (37895, 16413, 8), (38010, 19004, 5), (38073, 4063, 0), (38109, 24739, 11), (38858, 9071, 5), (39260, 6573, 11), (39415, 6005, 11), (39668, 4765, 7),
  (39793, 9032, 1), (39796, 1512, 8), (39860, 40129, 3), (39949, 18917, 1), (39949, 18917, 10), (39949, 23959, 4), (39949, 23959, 6), (39949, 23959, 11),
  (40012, 16980, 11), (40017, 11010, 5), (40017, 11010, 9), (40080, 31713, 8), (40133, 24438, 6), (40133, 24438, 11), (40201, 5835, 2), (40201, 7825, 5),
  (40217, 10941, 7), (40217, 34090, 3), (40217, 34154, 3), (40308, 19418, 10),
]

def depthFiveAPCQIHoles (c : Fin 40320) : Nat :=
  rowBits c (depthFiveAPCQIHolePositions.map pairedOfLegacy)

def depthFiveAPCQIUndo (i : Fin 5) : List (Fin 18) :=
  (#v[[6, 16, 0, 17, 2], [16, 13, 0, 17, 2], [8, 16, 0, 17, 2], [1, 16, 0, 17, 2], [7, 16, 0, 17, 2]] : Vector (List (Fin 18)) 5)[i.val]

def depthFiveAPCQIRepairWords (i : Fin 5) : List CosetSolutionWord :=
  (#v[
    depthFiveAPCQIRepairWordsCase0Part0 ++ depthFiveAPCQIRepairWordsCase0Part1 ++ depthFiveAPCQIRepairWordsCase0Part2 ++ depthFiveAPCQIRepairWordsCase0Part3,
    depthFiveAPCQIRepairWordsCase1Part0 ++ depthFiveAPCQIRepairWordsCase1Part1 ++ depthFiveAPCQIRepairWordsCase1Part2 ++ depthFiveAPCQIRepairWordsCase1Part3,
    depthFiveAPCQIRepairWordsCase2Part0 ++ depthFiveAPCQIRepairWordsCase2Part1 ++ depthFiveAPCQIRepairWordsCase2Part2 ++ depthFiveAPCQIRepairWordsCase2Part3,
    depthFiveAPCQIRepairWordsCase3Part0 ++ depthFiveAPCQIRepairWordsCase3Part1 ++ depthFiveAPCQIRepairWordsCase3Part2 ++ depthFiveAPCQIRepairWordsCase3Part3,
    depthFiveAPCQIRepairWordsCase4Part0 ++ depthFiveAPCQIRepairWordsCase4Part1 ++ depthFiveAPCQIRepairWordsCase4Part2 ++ depthFiveAPCQIRepairWordsCase4Part3,
  ] : Vector (List CosetSolutionWord) 5)[i.val]

private theorem depthFiveAPCQIRepairWords_checked (i : Fin 5) :
    (depthFiveAPCQIRepairWords i).all (CosetSolutionWord.check (depthFiveAPCQIUndo i) 20) = true := by
  fin_cases i
  · change (depthFiveAPCQIRepairWordsCase0Part0 ++ depthFiveAPCQIRepairWordsCase0Part1 ++ depthFiveAPCQIRepairWordsCase0Part2 ++ depthFiveAPCQIRepairWordsCase0Part3).all (CosetSolutionWord.check [6, 16, 0, 17, 2] 20) = true
    simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase0Part0_checked, depthFiveAPCQIRepairWordsCase0Part1_checked, depthFiveAPCQIRepairWordsCase0Part2_checked, depthFiveAPCQIRepairWordsCase0Part3_checked]
  · change (depthFiveAPCQIRepairWordsCase1Part0 ++ depthFiveAPCQIRepairWordsCase1Part1 ++ depthFiveAPCQIRepairWordsCase1Part2 ++ depthFiveAPCQIRepairWordsCase1Part3).all (CosetSolutionWord.check [16, 13, 0, 17, 2] 20) = true
    simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase1Part0_checked, depthFiveAPCQIRepairWordsCase1Part1_checked, depthFiveAPCQIRepairWordsCase1Part2_checked, depthFiveAPCQIRepairWordsCase1Part3_checked]
  · change (depthFiveAPCQIRepairWordsCase2Part0 ++ depthFiveAPCQIRepairWordsCase2Part1 ++ depthFiveAPCQIRepairWordsCase2Part2 ++ depthFiveAPCQIRepairWordsCase2Part3).all (CosetSolutionWord.check [8, 16, 0, 17, 2] 20) = true
    simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase2Part0_checked, depthFiveAPCQIRepairWordsCase2Part1_checked, depthFiveAPCQIRepairWordsCase2Part2_checked, depthFiveAPCQIRepairWordsCase2Part3_checked]
  · change (depthFiveAPCQIRepairWordsCase3Part0 ++ depthFiveAPCQIRepairWordsCase3Part1 ++ depthFiveAPCQIRepairWordsCase3Part2 ++ depthFiveAPCQIRepairWordsCase3Part3).all (CosetSolutionWord.check [1, 16, 0, 17, 2] 20) = true
    simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase3Part0_checked, depthFiveAPCQIRepairWordsCase3Part1_checked, depthFiveAPCQIRepairWordsCase3Part2_checked, depthFiveAPCQIRepairWordsCase3Part3_checked]
  · change (depthFiveAPCQIRepairWordsCase4Part0 ++ depthFiveAPCQIRepairWordsCase4Part1 ++ depthFiveAPCQIRepairWordsCase4Part2 ++ depthFiveAPCQIRepairWordsCase4Part3).all (CosetSolutionWord.check [7, 16, 0, 17, 2] 20) = true
    simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase4Part0_checked, depthFiveAPCQIRepairWordsCase4Part1_checked, depthFiveAPCQIRepairWordsCase4Part2_checked, depthFiveAPCQIRepairWordsCase4Part3_checked]

private theorem depthFiveAPCQIRepairWords_positions (i : Fin 5) :
    (depthFiveAPCQIRepairWords i).map CosetSolutionWord.position = depthFiveAPCQIHolePositions := by
  fin_cases i <;> decide +kernel

private theorem depthFiveAPCQIUndo_correct (i : Fin 5) :
    eval action ((depthFiveAPCQIUndo i).map turnAt) =
      (eval action ((depthFiveAPCQIBase i).map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  fin_cases i <;> rfl

theorem depthFiveAPCQIRepairs_sound (i : Fin 5) (c : Fin 40320) :
    CosetRowSound (eval action ((depthFiveAPCQIBase i).map turnAt)) 20 c (depthFiveAPCQIHoles c) := by
  have sound := CosetSolutionWord.rows_sound (depthFiveAPCQIUndo_correct i) (depthFiveAPCQIRepairWords_checked i) c
  simpa only [CosetSolutionWord.rows, depthFiveAPCQIHoles, ← depthFiveAPCQIRepairWords_positions i,
    List.map_map, Function.comp_def] using sound

theorem depthFiveAPCQI_solved_of_rows (i : Fin 5)
    (rows : ∀ c, CosetRowSound (eval action ((depthFiveAPCQIBase i).map turnAt)) 20 c
      (physicalBits ^^^ depthFiveAPCQIHoles c))
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action ((depthFiveAPCQIBase i).map turnAt))) :
    SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows (depthFiveAPCQIBase i) _ reachable phase
  intro c q hc marked
  let coord := PairedPhaseTwo.coords q
  by_cases hole : (depthFiveAPCQIHoles c).testBit (bitIndex coord.2.1 coord.2.2) = true
  · exact depthFiveAPCQIRepairs_sound i c q hc hole
  · apply rows c q hc
    change (physicalBits ^^^ depthFiveAPCQIHoles c).testBit (bitIndex coord.2.1 coord.2.2) = true
    rw [Nat.testBit_xor, physicalBits_marked, Bool.eq_false_iff.mpr hole]
    rfl

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
