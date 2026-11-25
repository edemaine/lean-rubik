module

public import Rubik.OddHTMKernelDepthFourADMA
public import Rubik.OddHTMKernelRecordedCosetRow
import Mathlib.Tactic

/-! The subgroup rows and partial coset rows used by the second depth-four certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo WordCertificate

def depthFourADMAEntryImages (i : Fin 8) : Vector (Fin 8) 8 :=
  (#v[#v[0, 1, 2, 3, 4, 5, 6, 7], #v[0, 1, 7, 6, 4, 5, 3, 2], #v[3, 2, 1, 0, 4, 5, 6, 7], #v[3, 2, 7, 6, 4, 5, 0, 1], #v[0, 1, 2, 3, 7, 6, 5, 4], #v[0, 1, 4, 5, 7, 6, 3, 2], #v[3, 2, 1, 0, 7, 6, 5, 4], #v[3, 2, 4, 5, 7, 6, 0, 1]] : Vector (Vector (Fin 8) 8) 8)[i.val]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourADMAEntryImages_eq (i : Fin 8) :
    depthFourADMAEntryImages i = cornerAdjustmentImages (depthFourADMAEntry i).shift := by
  fin_cases i <;> decide +kernel

theorem depthFourADMAEntryImages_correct (i j : Fin 8) :
    (depthFourADMAEntryImages i)[j.val] = corners (routedPhaseWord (depthFourADMAEntry i).shift) j := by
  rw [depthFourADMAEntryImages_eq]
  exact cornerAdjustmentImages_spec _ _

def depthFourADMASeed (i : Fin 175) : Nat × Fin 40320 :=
  (#v[
    (15, 185), (15, 331), (15, 584), (15, 783), (15, 848), (15, 854),
    (15, 867), (15, 882), (15, 884), (15, 923), (15, 1154), (15, 1172),
    (15, 1199), (15, 1240), (15, 1274), (15, 3207), (15, 3210), (15, 3472),
    (15, 3739), (15, 5399), (15, 6159), (15, 6932), (15, 6950), (15, 10435),
    (15, 11564), (15, 14207), (15, 20088), (15, 20108), (16, 44), (16, 63),
    (16, 69), (16, 137), (16, 140), (16, 147), (16, 158), (16, 189),
    (16, 290), (16, 345), (16, 350), (16, 405), (16, 761), (16, 784),
    (16, 799), (16, 920), (16, 935), (16, 949), (16, 1119), (16, 1171),
    (16, 1280), (16, 1289), (16, 1360), (16, 1377), (16, 1380), (16, 1390),
    (16, 1412), (16, 1465), (16, 1497), (16, 1823), (16, 1953), (16, 2023),
    (16, 2071), (16, 2372), (16, 2605), (16, 2729), (16, 2759), (16, 2838),
    (16, 3044), (16, 3476), (16, 5224), (16, 5369), (16, 5374), (16, 5429),
    (16, 6035), (16, 6280), (16, 6387), (16, 6392), (16, 6440), (16, 6635),
    (16, 6922), (16, 6991), (16, 7106), (16, 7433), (16, 7635), (16, 7769),
    (16, 9687), (15, 1288), (15, 1291), (15, 2007), (15, 2328), (15, 3310),
    (15, 6087), (15, 6998), (15, 9179), (15, 19843), (16, 27), (16, 78),
    (16, 104), (16, 154), (16, 160), (16, 188), (16, 214), (16, 296),
    (16, 297), (16, 305), (16, 322), (16, 328), (16, 334), (16, 351),
    (16, 388), (16, 446), (16, 449), (16, 451), (16, 455), (16, 764),
    (16, 857), (16, 869), (16, 895), (16, 911), (16, 919), (16, 926),
    (16, 951), (16, 1035), (16, 1040), (16, 1105), (16, 1116), (16, 1159),
    (16, 1190), (16, 1216), (16, 1227), (16, 1229), (16, 1239), (16, 1265),
    (16, 1352), (16, 1361), (16, 1367), (16, 1387), (16, 1407), (16, 1409),
    (16, 1424), (16, 1439), (16, 1471), (16, 1527), (16, 1871), (16, 1888),
    (16, 1892), (16, 1916), (16, 1918), (16, 1930), (16, 1947), (16, 1967),
    (16, 1979), (16, 2001), (16, 2027), (16, 2122), (16, 2145), (16, 2289),
    (16, 2303), (16, 2362), (16, 2539), (16, 2637), (16, 3385), (16, 5373),
    (16, 5445), (16, 5789), (16, 5804), (16, 5843), (16, 5876), (16, 5879),
    (16, 6189), (16, 6203), (16, 6235), (16, 6947), (16, 7867), (16, 8560),
    (16, 8933)
  ] : Vector (Nat × Fin 40320) 175)[i.val]

def depthFourADMAPartialCorner (i : Fin 224) : Fin 40320 :=
  (#v[
    48, 72, 92, 240, 330, 600, 620, 650, 1028, 1032, 1052, 1368,
    1388, 1392, 2160, 2180, 2234, 2250, 2762, 2778, 2832, 2852, 4320, 4370,
    4386, 4562, 4578, 4608, 5191, 5263, 5272, 5455, 5510, 5554, 5599, 5608,
    6881, 6948, 6959, 6988, 6993, 7062, 8047, 8056, 8147, 8151, 8483, 8487,
    8502, 8517, 8767, 8795, 8799, 9025, 9059, 9063, 11201, 11268, 11279, 11308,
    11313, 11382, 11551, 11560, 11632, 11887, 11896, 11991, 12016, 12035, 13024, 13070,
    13075, 13499, 13503, 13548, 13707, 13714, 13759, 13768, 14068, 14073, 14123, 14127,
    15428, 15432, 15452, 15768, 15788, 15792, 15888, 15908, 15932, 16080, 16100, 16170,
    16460, 16490, 17540, 17594, 17610, 17880, 17900, 17954, 19680, 19700, 19730, 19746,
    20040, 20060, 20090, 20106, 21856, 21947, 21951, 22083, 22090, 22180, 22447, 22456,
    22547, 22551, 22883, 22887, 22902, 22917, 23209, 23257, 23273, 23305, 23388, 23572,
    23593, 23609, 23883, 23956, 23961, 24028, 24033, 24087, 25200, 25220, 25274, 25290,
    25802, 25818, 25872, 25892, 25988, 25992, 26012, 26570, 26586, 26610, 27408, 27432,
    27452, 27600, 27690, 27960, 27980, 28010, 29538, 29568, 29588, 30120, 30140, 30186,
    30240, 30290, 30306, 30482, 30498, 30528, 31008, 31028, 31032, 31052, 31250, 31266,
    31274, 31290, 32402, 32472, 32492, 32640, 32660, 32714, 34608, 34652, 34800, 34874,
    34890, 35180, 35210, 35226, 37094, 37099, 37116, 37127, 37327, 37336, 37355, 37359,
    38299, 38340, 38351, 38819, 38868, 38879, 39030, 39093, 39294, 39324, 39335, 39508,
    39513, 39597, 39727, 39755, 39759, 39985, 40019, 40023
  ] : Vector (Fin 40320) 224)[i.val]

def depthFourADMASource (code : Nat) : CosetRowSource 8 175 :=
  let move := (code >>> 49) % 32
  ⟨Fin.ofNat _ ((code >>> 1) % 8), Fin.ofNat _ ((code >>> 4) % 65536),
    Fin.ofNat _ ((code >>> 20) % 16), code.testBit 24, Fin.ofNat _ ((code >>> 25) % 65536),
    Fin.ofNat _ ((code >>> 41) % 256), if move = 0 then [] else [(Fin.ofNat _ (move - 1), decide (10 ≤ move - 1))]⟩

def depthFourADMACorner (b : Fin 630) (j : Fin 64) : Fin 40320 :=
  ⟨64 * b.val + j.val, by have := b.isLt; have := j.isLt; omega⟩

def depthFourADMARowCode (block : Nat) (j : Fin 64) : Nat := (block >>> (54 * j.val)) % 2 ^ 54

def checkDepthFourADMARow (corner : Fin 40320) (code : Nat) : Bool :=
  if code.testBit 0 then corner == depthFourADMAPartialCorner (Fin.ofNat _ (code >>> 1))
  else (depthFourADMASource code).checkRecorded depthFourADMAEntry depthFourADMAEntryImages depthFourADMASeed 20 corner

def checkDepthFourADMABlock (b : Fin 630) (block : Nat) : Bool :=
  (List.finRange 64).all fun j => checkDepthFourADMARow (depthFourADMACorner b j) (depthFourADMARowCode block j)

theorem checkDepthFourADMARow_sound
    (seeds : ∀ i, RowSound (depthFourADMASeed i).1 (depthFourADMASeed i).2 physicalBits)
    (partialRows : ∀ i, CosetRowSound (eval action (depthFourADMA.map turnAt)) 20
      (depthFourADMAPartialCorner i) physicalBits)
    {corner : Fin 40320} {code : Nat} (checked : checkDepthFourADMARow corner code = true) :
    CosetRowSound (eval action (depthFourADMA.map turnAt)) 20 corner physicalBits := by
  cases h : code.testBit 0
  · have check : (depthFourADMASource code).checkRecorded depthFourADMAEntry
        depthFourADMAEntryImages depthFourADMASeed 20 corner = true := by
      simpa only [checkDepthFourADMARow, h, Bool.false_eq_true, ite_false] using checked
    exact CosetRowSource.sound_recorded (depthFourADMAEntry_checked _) (depthFourADMAEntryImages_correct _)
      (seeds _) check
  · have same : corner = depthFourADMAPartialCorner (Fin.ofNat _ (code >>> 1)) := by
      simpa only [checkDepthFourADMARow, h, ite_true, beq_iff_eq] using checked
    rw [same]
    exact partialRows _

/-- The checked blocks cover every corner coordinate of the second depth-four coset. -/
theorem depthFourADMA_solved_of_rows
    (seeds : ∀ i, RowSound (depthFourADMASeed i).1 (depthFourADMASeed i).2 physicalBits)
    (partialRows : ∀ i, CosetRowSound (eval action (depthFourADMA.map turnAt)) 20
      (depthFourADMAPartialCorner i) physicalBits)
    (blocks : ∀ b, ∃ data, checkDepthFourADMABlock b data = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action (depthFourADMA.map turnAt))) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFourADMA _ reachable phase
  intro corner
  let b : Fin 630 := ⟨corner.val / 64, by have := corner.isLt; omega⟩
  let j : Fin 64 := ⟨corner.val % 64, Nat.mod_lt _ (by decide)⟩
  have eq : depthFourADMACorner b j = corner := Fin.ext (Nat.div_add_mod corner.val 64)
  obtain ⟨data, checked⟩ := blocks b
  exact eq ▸ checkDepthFourADMARow_sound seeds partialRows
    (List.all_eq_true.mp checked j (List.mem_finRange j))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
