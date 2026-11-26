module

public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart0
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart1
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart2
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart3
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart4
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart5
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart6
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart7
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart8
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart9
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart10
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart11
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart12
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart13
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart14
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart15
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart16
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart17
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart18
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart19
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart20
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart21
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart22
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart23
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart24
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart25
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart26
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart27
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart28
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart29
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart30
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart31
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart32
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart33
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart34
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart35
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart36
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart37
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart38
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart39
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart40
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart41
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart42
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart43
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart44
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart45
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart46
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart47
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart48
public import Rubik.OddHTMKernelDepthFiveMHNGMRepairPart49
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMHNGMRepairs : Fin 40320 → List CosetSolutionColumn :=
  (chooseMHNGMRepairs 20644 (chooseMHNGMRepairs 9537 (chooseMHNGMRepairs 2980 (chooseMHNGMRepairs 2241 (chooseMHNGMRepairs 1460 (fun _ => depthFiveMHNGMRepairs0) (chooseMHNGMRepairs 2236 (fun _ => depthFiveMHNGMRepairs1) (fun _ => depthFiveMHNGMRepairs2))) (chooseMHNGMRepairs 2244 (fun _ => depthFiveMHNGMRepairs3) (chooseMHNGMRepairs 2255 (fun _ => depthFiveMHNGMRepairs4) (fun _ => depthFiveMHNGMRepairs5)))) (chooseMHNGMRepairs 7002 (chooseMHNGMRepairs 4377 (fun _ => depthFiveMHNGMRepairs6) (chooseMHNGMRepairs 5183 (fun _ => depthFiveMHNGMRepairs7) (fun _ => depthFiveMHNGMRepairs8))) (chooseMHNGMRepairs 8807 (fun _ => depthFiveMHNGMRepairs9) (chooseMHNGMRepairs 9532 (fun _ => depthFiveMHNGMRepairs10) (fun _ => depthFiveMHNGMRepairs11))))) (chooseMHNGMRepairs 14455 (chooseMHNGMRepairs 11532 (chooseMHNGMRepairs 9714 (fun _ => depthFiveMHNGMRepairs12) (chooseMHNGMRepairs 10096 (fun _ => depthFiveMHNGMRepairs13) (fun _ => depthFiveMHNGMRepairs14))) (chooseMHNGMRepairs 13072 (fun _ => depthFiveMHNGMRepairs15) (chooseMHNGMRepairs 13720 (fun _ => depthFiveMHNGMRepairs16) (fun _ => depthFiveMHNGMRepairs17)))) (chooseMHNGMRepairs 18460 (chooseMHNGMRepairs 15634 (fun _ => depthFiveMHNGMRepairs18) (chooseMHNGMRepairs 16696 (fun _ => depthFiveMHNGMRepairs19) (fun _ => depthFiveMHNGMRepairs20))) (chooseMHNGMRepairs 18468 (chooseMHNGMRepairs 18465 (fun _ => depthFiveMHNGMRepairs21) (fun _ => depthFiveMHNGMRepairs22)) (chooseMHNGMRepairs 19233 (fun _ => depthFiveMHNGMRepairs23) (fun _ => depthFiveMHNGMRepairs24)))))) (chooseMHNGMRepairs 30484 (chooseMHNGMRepairs 27240 (chooseMHNGMRepairs 23620 (chooseMHNGMRepairs 22080 (fun _ => depthFiveMHNGMRepairs25) (chooseMHNGMRepairs 22828 (fun _ => depthFiveMHNGMRepairs26) (fun _ => depthFiveMHNGMRepairs27))) (chooseMHNGMRepairs 25012 (fun _ => depthFiveMHNGMRepairs28) (chooseMHNGMRepairs 26572 (fun _ => depthFiveMHNGMRepairs29) (fun _ => depthFiveMHNGMRepairs30)))) (chooseMHNGMRepairs 27960 (chooseMHNGMRepairs 27256 (fun _ => depthFiveMHNGMRepairs31) (chooseMHNGMRepairs 27260 (fun _ => depthFiveMHNGMRepairs32) (fun _ => depthFiveMHNGMRepairs33))) (chooseMHNGMRepairs 28799 (fun _ => depthFiveMHNGMRepairs34) (chooseMHNGMRepairs 29428 (fun _ => depthFiveMHNGMRepairs35) (fun _ => depthFiveMHNGMRepairs36))))) (chooseMHNGMRepairs 34852 (chooseMHNGMRepairs 31284 (chooseMHNGMRepairs 31276 (fun _ => depthFiveMHNGMRepairs37) (chooseMHNGMRepairs 31281 (fun _ => depthFiveMHNGMRepairs38) (fun _ => depthFiveMHNGMRepairs39))) (chooseMHNGMRepairs 31295 (fun _ => depthFiveMHNGMRepairs40) (chooseMHNGMRepairs 31940 (fun _ => depthFiveMHNGMRepairs41) (fun _ => depthFiveMHNGMRepairs42)))) (chooseMHNGMRepairs 36460 (chooseMHNGMRepairs 35626 (fun _ => depthFiveMHNGMRepairs43) (chooseMHNGMRepairs 35649 (fun _ => depthFiveMHNGMRepairs44) (fun _ => depthFiveMHNGMRepairs45))) (chooseMHNGMRepairs 39287 (chooseMHNGMRepairs 37881 (fun _ => depthFiveMHNGMRepairs46) (fun _ => depthFiveMHNGMRepairs47)) (chooseMHNGMRepairs 40031 (fun _ => depthFiveMHNGMRepairs48) (fun _ => depthFiveMHNGMRepairs49)))))))

theorem depthFiveMHNGMRepairs_checked (c : Fin 40320) :
    (depthFiveMHNGMRepairs c).all (CosetSolutionColumn.check depthFiveMHNGMUndo 20) = true :=
  (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs0_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs1_checked) (fun _ => depthFiveMHNGMRepairs2_checked))) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs3_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs4_checked) (fun _ => depthFiveMHNGMRepairs5_checked)))) (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs6_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs7_checked) (fun _ => depthFiveMHNGMRepairs8_checked))) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs9_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs10_checked) (fun _ => depthFiveMHNGMRepairs11_checked))))) (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs12_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs13_checked) (fun _ => depthFiveMHNGMRepairs14_checked))) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs15_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs16_checked) (fun _ => depthFiveMHNGMRepairs17_checked)))) (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs18_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs19_checked) (fun _ => depthFiveMHNGMRepairs20_checked))) (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs21_checked) (fun _ => depthFiveMHNGMRepairs22_checked)) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs23_checked) (fun _ => depthFiveMHNGMRepairs24_checked)))))) (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs25_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs26_checked) (fun _ => depthFiveMHNGMRepairs27_checked))) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs28_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs29_checked) (fun _ => depthFiveMHNGMRepairs30_checked)))) (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs31_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs32_checked) (fun _ => depthFiveMHNGMRepairs33_checked))) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs34_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs35_checked) (fun _ => depthFiveMHNGMRepairs36_checked))))) (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs37_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs38_checked) (fun _ => depthFiveMHNGMRepairs39_checked))) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs40_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs41_checked) (fun _ => depthFiveMHNGMRepairs42_checked)))) (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs43_checked) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs44_checked) (fun _ => depthFiveMHNGMRepairs45_checked))) (chooseMHNGMRepairs_checked (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs46_checked) (fun _ => depthFiveMHNGMRepairs47_checked)) (chooseMHNGMRepairs_checked (fun _ => depthFiveMHNGMRepairs48_checked) (fun _ => depthFiveMHNGMRepairs49_checked))))))) c

def depthFiveMHNGMHoles (c : Fin 40320) : List (Fin 40320) :=
  cosetSolutionEdges (depthFiveMHNGMRepairs c) c

theorem depthFiveMHNGMHoles_sound (c : Fin 40320) :
    CosetRowSound (eval action (depthFiveMHNGMBase.map turnAt)) 20 c
      (rawColumnHoleBits c (depthFiveMHNGMHoles c)) :=
  cosetSolutionEdges_sound depthFiveMHNGMUndo_correct (depthFiveMHNGMRepairs_checked c) c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
