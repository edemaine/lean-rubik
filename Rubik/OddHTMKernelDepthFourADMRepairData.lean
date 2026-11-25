module

public import Rubik.OddHTMKernelDepthFourADMRepairDataPart0
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart1
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart2
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart3
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart4
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart5
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart6
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart7
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart8
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart9
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart10
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart11
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart12
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart13
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart14
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart15
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart16
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart17
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart18
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart19
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart20
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart21
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart22
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart23
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart24
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart25
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart26
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart27
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart28
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart29
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart30
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart31
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart32
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart33
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart34
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart35
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart36
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart37
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart38
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart39
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart40
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart41
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart42
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart43
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart44
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart45
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart46
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart47
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart48
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart49
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart50
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart51
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart52
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart53
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart54
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart55
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart56
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart57
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart58
public import Rubik.OddHTMKernelDepthFourADMRepairDataPart59
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def chooseADMRepairs (cut : Nat) (left right : Fin 40320 → List ADMRepairColumn)
    (c : Fin 40320) : List ADMRepairColumn :=
  if c.val < cut then left c else right c

private theorem chooseADMRepairs_sound {cut : Nat} {left right : Fin 40320 → List ADMRepairColumn}
    (hl : ∀ c, (left c).all ADMRepairColumn.check = true)
    (hr : ∀ c, (right c).all ADMRepairColumn.check = true) (c : Fin 40320) :
    (chooseADMRepairs cut left right c).all ADMRepairColumn.check = true := by
  unfold chooseADMRepairs
  split
  · exact hl c
  · exact hr c

def depthFourADMRepairColumns : Fin 40320 → List ADMRepairColumn :=
  (chooseADMRepairs 22277 (chooseADMRepairs 11367 (chooseADMRepairs 4652 (chooseADMRepairs 1368 (chooseADMRepairs 306 (fun _ => depthFourADMRepairColumns0) (chooseADMRepairs 794 (fun _ => depthFourADMRepairColumns1) (fun _ => depthFourADMRepairColumns2))) (chooseADMRepairs 2762 (chooseADMRepairs 2180 (fun _ => depthFourADMRepairColumns3) (fun _ => depthFourADMRepairColumns4)) (chooseADMRepairs 4370 (fun _ => depthFourADMRepairColumns5) (fun _ => depthFourADMRepairColumns6)))) (chooseADMRepairs 7974 (chooseADMRepairs 5599 (chooseADMRepairs 5263 (fun _ => depthFourADMRepairColumns7) (fun _ => depthFourADMRepairColumns8)) (chooseADMRepairs 6616 (fun _ => depthFourADMRepairColumns9) (fun _ => depthFourADMRepairColumns10))) (chooseADMRepairs 8795 (chooseADMRepairs 8517 (fun _ => depthFourADMRepairColumns11) (fun _ => depthFourADMRepairColumns12)) (chooseADMRepairs 10927 (fun _ => depthFourADMRepairColumns13) (fun _ => depthFourADMRepairColumns14))))) (chooseADMRepairs 15432 (chooseADMRepairs 12111 (chooseADMRepairs 11551 (fun _ => depthFourADMRepairColumns15) (chooseADMRepairs 11887 (fun _ => depthFourADMRepairColumns16) (fun _ => depthFourADMRepairColumns17))) (chooseADMRepairs 13759 (chooseADMRepairs 13337 (fun _ => depthFourADMRepairColumns18) (fun _ => depthFourADMRepairColumns19)) (chooseADMRepairs 14073 (fun _ => depthFourADMRepairColumns20) (fun _ => depthFourADMRepairColumns21)))) (chooseADMRepairs 17900 (chooseADMRepairs 16059 (chooseADMRepairs 15738 (fun _ => depthFourADMRepairColumns22) (fun _ => depthFourADMRepairColumns23)) (chooseADMRepairs 17352 (fun _ => depthFourADMRepairColumns24) (fun _ => depthFourADMRepairColumns25))) (chooseADMRepairs 20060 (chooseADMRepairs 19746 (fun _ => depthFourADMRepairColumns26) (fun _ => depthFourADMRepairColumns27)) (chooseADMRepairs 21875 (fun _ => depthFourADMRepairColumns28) (fun _ => depthFourADMRepairColumns29)))))) (chooseADMRepairs 30498 (chooseADMRepairs 25512 (chooseADMRepairs 23257 (chooseADMRepairs 22705 (fun _ => depthFourADMRepairColumns30) (chooseADMRepairs 22917 (fun _ => depthFourADMRepairColumns31) (fun _ => depthFourADMRepairColumns32))) (chooseADMRepairs 23956 (chooseADMRepairs 23593 (fun _ => depthFourADMRepairColumns33) (fun _ => depthFourADMRepairColumns34)) (chooseADMRepairs 24293 (fun _ => depthFourADMRepairColumns35) (fun _ => depthFourADMRepairColumns36)))) (chooseADMRepairs 27980 (chooseADMRepairs 26586 (chooseADMRepairs 26226 (fun _ => depthFourADMRepairColumns37) (fun _ => depthFourADMRepairColumns38)) (chooseADMRepairs 27452 (fun _ => depthFourADMRepairColumns39) (fun _ => depthFourADMRepairColumns40))) (chooseADMRepairs 29780 (chooseADMRepairs 29588 (fun _ => depthFourADMRepairColumns41) (fun _ => depthFourADMRepairColumns42)) (chooseADMRepairs 30330 (fun _ => depthFourADMRepairColumns43) (fun _ => depthFourADMRepairColumns44))))) (chooseADMRepairs 37127 (chooseADMRepairs 32468 (chooseADMRepairs 31028 (fun _ => depthFourADMRepairColumns45) (chooseADMRepairs 31250 (fun _ => depthFourADMRepairColumns46) (fun _ => depthFourADMRepairColumns47))) (chooseADMRepairs 34800 (chooseADMRepairs 32660 (fun _ => depthFourADMRepairColumns48) (fun _ => depthFourADMRepairColumns49)) (chooseADMRepairs 35210 (fun _ => depthFourADMRepairColumns50) (fun _ => depthFourADMRepairColumns51)))) (chooseADMRepairs 39335 (chooseADMRepairs 38316 (chooseADMRepairs 37327 (fun _ => depthFourADMRepairColumns52) (fun _ => depthFourADMRepairColumns53)) (chooseADMRepairs 38868 (fun _ => depthFourADMRepairColumns54) (fun _ => depthFourADMRepairColumns55))) (chooseADMRepairs 39610 (chooseADMRepairs 39513 (fun _ => depthFourADMRepairColumns56) (fun _ => depthFourADMRepairColumns57)) (chooseADMRepairs 40182 (fun _ => depthFourADMRepairColumns58) (fun _ => depthFourADMRepairColumns59)))))))

theorem depthFourADMRepairColumns_checked (c : Fin 40320) :
    (depthFourADMRepairColumns c).all ADMRepairColumn.check = true :=
  (chooseADMRepairs_sound (chooseADMRepairs_sound (chooseADMRepairs_sound (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns0_checked) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns1_checked) (fun _ => depthFourADMRepairColumns2_checked))) (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns3_checked) (fun _ => depthFourADMRepairColumns4_checked)) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns5_checked) (fun _ => depthFourADMRepairColumns6_checked)))) (chooseADMRepairs_sound (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns7_checked) (fun _ => depthFourADMRepairColumns8_checked)) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns9_checked) (fun _ => depthFourADMRepairColumns10_checked))) (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns11_checked) (fun _ => depthFourADMRepairColumns12_checked)) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns13_checked) (fun _ => depthFourADMRepairColumns14_checked))))) (chooseADMRepairs_sound (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns15_checked) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns16_checked) (fun _ => depthFourADMRepairColumns17_checked))) (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns18_checked) (fun _ => depthFourADMRepairColumns19_checked)) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns20_checked) (fun _ => depthFourADMRepairColumns21_checked)))) (chooseADMRepairs_sound (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns22_checked) (fun _ => depthFourADMRepairColumns23_checked)) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns24_checked) (fun _ => depthFourADMRepairColumns25_checked))) (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns26_checked) (fun _ => depthFourADMRepairColumns27_checked)) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns28_checked) (fun _ => depthFourADMRepairColumns29_checked)))))) (chooseADMRepairs_sound (chooseADMRepairs_sound (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns30_checked) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns31_checked) (fun _ => depthFourADMRepairColumns32_checked))) (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns33_checked) (fun _ => depthFourADMRepairColumns34_checked)) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns35_checked) (fun _ => depthFourADMRepairColumns36_checked)))) (chooseADMRepairs_sound (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns37_checked) (fun _ => depthFourADMRepairColumns38_checked)) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns39_checked) (fun _ => depthFourADMRepairColumns40_checked))) (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns41_checked) (fun _ => depthFourADMRepairColumns42_checked)) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns43_checked) (fun _ => depthFourADMRepairColumns44_checked))))) (chooseADMRepairs_sound (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns45_checked) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns46_checked) (fun _ => depthFourADMRepairColumns47_checked))) (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns48_checked) (fun _ => depthFourADMRepairColumns49_checked)) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns50_checked) (fun _ => depthFourADMRepairColumns51_checked)))) (chooseADMRepairs_sound (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns52_checked) (fun _ => depthFourADMRepairColumns53_checked)) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns54_checked) (fun _ => depthFourADMRepairColumns55_checked))) (chooseADMRepairs_sound (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns56_checked) (fun _ => depthFourADMRepairColumns57_checked)) (chooseADMRepairs_sound (fun _ => depthFourADMRepairColumns58_checked) (fun _ => depthFourADMRepairColumns59_checked))))))) c

def depthFourADMRecordedHoles (c : Fin 40320) : List (Fin 40320) :=
  admRepairEdges (depthFourADMRepairColumns c) c

theorem depthFourADMRecordedHoles_sound (last : Fin 18) (c : Fin 40320) :
    CosetRowSound (eval action ((depthFourADMWord last).map WordCertificate.turnAt)) 20 c
      (rawColumnHoleBits c (depthFourADMRecordedHoles c)) :=
  admRepairEdges_sound last (depthFourADMRepairColumns_checked c) c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
