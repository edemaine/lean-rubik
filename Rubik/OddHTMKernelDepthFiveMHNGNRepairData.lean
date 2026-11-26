module

public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart0
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart1
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart2
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart3
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart4
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart5
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart6
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart7
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart8
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart9
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart10
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart11
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart12
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart13
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart14
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart15
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart16
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart17
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart18
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart19
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart20
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart21
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart22
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart23
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart24
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart25
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart26
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart27
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart28
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart29
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart30
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart31
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart32
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart33
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart34
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart35
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart36
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart37
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart38
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart39
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart40
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart41
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart42
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart43
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart44
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart45
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart46
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart47
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart48
public import Rubik.OddHTMKernelDepthFiveMHNGNRepairPart49
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMHNGNRepairs : Fin 40320 → List CosetSolutionColumn :=
  (chooseMHNGNRepairs 20644 (chooseMHNGNRepairs 9537 (chooseMHNGNRepairs 2980 (chooseMHNGNRepairs 2241 (chooseMHNGNRepairs 1460 (fun _ => depthFiveMHNGNRepairs0) (chooseMHNGNRepairs 2236 (fun _ => depthFiveMHNGNRepairs1) (fun _ => depthFiveMHNGNRepairs2))) (chooseMHNGNRepairs 2244 (fun _ => depthFiveMHNGNRepairs3) (chooseMHNGNRepairs 2255 (fun _ => depthFiveMHNGNRepairs4) (fun _ => depthFiveMHNGNRepairs5)))) (chooseMHNGNRepairs 7002 (chooseMHNGNRepairs 4377 (fun _ => depthFiveMHNGNRepairs6) (chooseMHNGNRepairs 5183 (fun _ => depthFiveMHNGNRepairs7) (fun _ => depthFiveMHNGNRepairs8))) (chooseMHNGNRepairs 8807 (fun _ => depthFiveMHNGNRepairs9) (chooseMHNGNRepairs 9532 (fun _ => depthFiveMHNGNRepairs10) (fun _ => depthFiveMHNGNRepairs11))))) (chooseMHNGNRepairs 14455 (chooseMHNGNRepairs 11532 (chooseMHNGNRepairs 9714 (fun _ => depthFiveMHNGNRepairs12) (chooseMHNGNRepairs 10096 (fun _ => depthFiveMHNGNRepairs13) (fun _ => depthFiveMHNGNRepairs14))) (chooseMHNGNRepairs 13072 (fun _ => depthFiveMHNGNRepairs15) (chooseMHNGNRepairs 13720 (fun _ => depthFiveMHNGNRepairs16) (fun _ => depthFiveMHNGNRepairs17)))) (chooseMHNGNRepairs 18460 (chooseMHNGNRepairs 15634 (fun _ => depthFiveMHNGNRepairs18) (chooseMHNGNRepairs 16696 (fun _ => depthFiveMHNGNRepairs19) (fun _ => depthFiveMHNGNRepairs20))) (chooseMHNGNRepairs 18468 (chooseMHNGNRepairs 18465 (fun _ => depthFiveMHNGNRepairs21) (fun _ => depthFiveMHNGNRepairs22)) (chooseMHNGNRepairs 19233 (fun _ => depthFiveMHNGNRepairs23) (fun _ => depthFiveMHNGNRepairs24)))))) (chooseMHNGNRepairs 30484 (chooseMHNGNRepairs 27240 (chooseMHNGNRepairs 23620 (chooseMHNGNRepairs 22080 (fun _ => depthFiveMHNGNRepairs25) (chooseMHNGNRepairs 22828 (fun _ => depthFiveMHNGNRepairs26) (fun _ => depthFiveMHNGNRepairs27))) (chooseMHNGNRepairs 25012 (fun _ => depthFiveMHNGNRepairs28) (chooseMHNGNRepairs 26572 (fun _ => depthFiveMHNGNRepairs29) (fun _ => depthFiveMHNGNRepairs30)))) (chooseMHNGNRepairs 27960 (chooseMHNGNRepairs 27256 (fun _ => depthFiveMHNGNRepairs31) (chooseMHNGNRepairs 27260 (fun _ => depthFiveMHNGNRepairs32) (fun _ => depthFiveMHNGNRepairs33))) (chooseMHNGNRepairs 28799 (fun _ => depthFiveMHNGNRepairs34) (chooseMHNGNRepairs 29428 (fun _ => depthFiveMHNGNRepairs35) (fun _ => depthFiveMHNGNRepairs36))))) (chooseMHNGNRepairs 34852 (chooseMHNGNRepairs 31284 (chooseMHNGNRepairs 31276 (fun _ => depthFiveMHNGNRepairs37) (chooseMHNGNRepairs 31281 (fun _ => depthFiveMHNGNRepairs38) (fun _ => depthFiveMHNGNRepairs39))) (chooseMHNGNRepairs 31295 (fun _ => depthFiveMHNGNRepairs40) (chooseMHNGNRepairs 31940 (fun _ => depthFiveMHNGNRepairs41) (fun _ => depthFiveMHNGNRepairs42)))) (chooseMHNGNRepairs 36460 (chooseMHNGNRepairs 35626 (fun _ => depthFiveMHNGNRepairs43) (chooseMHNGNRepairs 35649 (fun _ => depthFiveMHNGNRepairs44) (fun _ => depthFiveMHNGNRepairs45))) (chooseMHNGNRepairs 39287 (chooseMHNGNRepairs 37881 (fun _ => depthFiveMHNGNRepairs46) (fun _ => depthFiveMHNGNRepairs47)) (chooseMHNGNRepairs 40031 (fun _ => depthFiveMHNGNRepairs48) (fun _ => depthFiveMHNGNRepairs49)))))))

theorem depthFiveMHNGNRepairs_checked (c : Fin 40320) :
    (depthFiveMHNGNRepairs c).all (CosetSolutionColumn.check depthFiveMHNGNUndo 20) = true :=
  (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs0_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs1_checked) (fun _ => depthFiveMHNGNRepairs2_checked))) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs3_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs4_checked) (fun _ => depthFiveMHNGNRepairs5_checked)))) (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs6_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs7_checked) (fun _ => depthFiveMHNGNRepairs8_checked))) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs9_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs10_checked) (fun _ => depthFiveMHNGNRepairs11_checked))))) (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs12_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs13_checked) (fun _ => depthFiveMHNGNRepairs14_checked))) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs15_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs16_checked) (fun _ => depthFiveMHNGNRepairs17_checked)))) (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs18_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs19_checked) (fun _ => depthFiveMHNGNRepairs20_checked))) (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs21_checked) (fun _ => depthFiveMHNGNRepairs22_checked)) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs23_checked) (fun _ => depthFiveMHNGNRepairs24_checked)))))) (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs25_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs26_checked) (fun _ => depthFiveMHNGNRepairs27_checked))) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs28_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs29_checked) (fun _ => depthFiveMHNGNRepairs30_checked)))) (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs31_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs32_checked) (fun _ => depthFiveMHNGNRepairs33_checked))) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs34_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs35_checked) (fun _ => depthFiveMHNGNRepairs36_checked))))) (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs37_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs38_checked) (fun _ => depthFiveMHNGNRepairs39_checked))) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs40_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs41_checked) (fun _ => depthFiveMHNGNRepairs42_checked)))) (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs43_checked) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs44_checked) (fun _ => depthFiveMHNGNRepairs45_checked))) (chooseMHNGNRepairs_checked (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs46_checked) (fun _ => depthFiveMHNGNRepairs47_checked)) (chooseMHNGNRepairs_checked (fun _ => depthFiveMHNGNRepairs48_checked) (fun _ => depthFiveMHNGNRepairs49_checked))))))) c

def depthFiveMHNGNHoles (c : Fin 40320) : List (Fin 40320) :=
  cosetSolutionEdges (depthFiveMHNGNRepairs c) c

theorem depthFiveMHNGNHoles_sound (c : Fin 40320) :
    CosetRowSound (eval action (depthFiveMHNGNBase.map turnAt)) 20 c
      (rawColumnHoleBits c (depthFiveMHNGNHoles c)) :=
  cosetSolutionEdges_sound depthFiveMHNGNUndo_correct (depthFiveMHNGNRepairs_checked c) c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
