module

public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart0
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart1
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart2
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart3
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart4
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart5
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart6
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart7
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart8
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart9
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart10
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart11
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart12
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart13
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart14
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart15
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart16
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart17
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart18
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart19
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart20
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart21
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart22
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart23
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart24
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart25
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart26
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart27
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart28
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart29
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart30
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart31
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart32
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart33
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart34
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart35
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart36
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart37
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart38
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart39
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart40
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart41
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart42
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart43
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart44
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart45
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart46
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart47
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart48
public import Rubik.OddHTMKernelDepthFiveMHNGQRepairPart49
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMHNGQRepairs : Fin 40320 → List CosetSolutionColumn :=
  (chooseMHNGQRepairs 20644 (chooseMHNGQRepairs 9537 (chooseMHNGQRepairs 2980 (chooseMHNGQRepairs 2241 (chooseMHNGQRepairs 1460 (fun _ => depthFiveMHNGQRepairs0) (chooseMHNGQRepairs 2236 (fun _ => depthFiveMHNGQRepairs1) (fun _ => depthFiveMHNGQRepairs2))) (chooseMHNGQRepairs 2244 (fun _ => depthFiveMHNGQRepairs3) (chooseMHNGQRepairs 2255 (fun _ => depthFiveMHNGQRepairs4) (fun _ => depthFiveMHNGQRepairs5)))) (chooseMHNGQRepairs 7002 (chooseMHNGQRepairs 4377 (fun _ => depthFiveMHNGQRepairs6) (chooseMHNGQRepairs 5183 (fun _ => depthFiveMHNGQRepairs7) (fun _ => depthFiveMHNGQRepairs8))) (chooseMHNGQRepairs 8807 (fun _ => depthFiveMHNGQRepairs9) (chooseMHNGQRepairs 9532 (fun _ => depthFiveMHNGQRepairs10) (fun _ => depthFiveMHNGQRepairs11))))) (chooseMHNGQRepairs 14455 (chooseMHNGQRepairs 11532 (chooseMHNGQRepairs 9714 (fun _ => depthFiveMHNGQRepairs12) (chooseMHNGQRepairs 10096 (fun _ => depthFiveMHNGQRepairs13) (fun _ => depthFiveMHNGQRepairs14))) (chooseMHNGQRepairs 13072 (fun _ => depthFiveMHNGQRepairs15) (chooseMHNGQRepairs 13720 (fun _ => depthFiveMHNGQRepairs16) (fun _ => depthFiveMHNGQRepairs17)))) (chooseMHNGQRepairs 18460 (chooseMHNGQRepairs 15634 (fun _ => depthFiveMHNGQRepairs18) (chooseMHNGQRepairs 16696 (fun _ => depthFiveMHNGQRepairs19) (fun _ => depthFiveMHNGQRepairs20))) (chooseMHNGQRepairs 18468 (chooseMHNGQRepairs 18465 (fun _ => depthFiveMHNGQRepairs21) (fun _ => depthFiveMHNGQRepairs22)) (chooseMHNGQRepairs 19233 (fun _ => depthFiveMHNGQRepairs23) (fun _ => depthFiveMHNGQRepairs24)))))) (chooseMHNGQRepairs 30484 (chooseMHNGQRepairs 27240 (chooseMHNGQRepairs 23620 (chooseMHNGQRepairs 22080 (fun _ => depthFiveMHNGQRepairs25) (chooseMHNGQRepairs 22828 (fun _ => depthFiveMHNGQRepairs26) (fun _ => depthFiveMHNGQRepairs27))) (chooseMHNGQRepairs 25012 (fun _ => depthFiveMHNGQRepairs28) (chooseMHNGQRepairs 26572 (fun _ => depthFiveMHNGQRepairs29) (fun _ => depthFiveMHNGQRepairs30)))) (chooseMHNGQRepairs 27960 (chooseMHNGQRepairs 27256 (fun _ => depthFiveMHNGQRepairs31) (chooseMHNGQRepairs 27260 (fun _ => depthFiveMHNGQRepairs32) (fun _ => depthFiveMHNGQRepairs33))) (chooseMHNGQRepairs 28799 (fun _ => depthFiveMHNGQRepairs34) (chooseMHNGQRepairs 29428 (fun _ => depthFiveMHNGQRepairs35) (fun _ => depthFiveMHNGQRepairs36))))) (chooseMHNGQRepairs 34852 (chooseMHNGQRepairs 31284 (chooseMHNGQRepairs 31276 (fun _ => depthFiveMHNGQRepairs37) (chooseMHNGQRepairs 31281 (fun _ => depthFiveMHNGQRepairs38) (fun _ => depthFiveMHNGQRepairs39))) (chooseMHNGQRepairs 31295 (fun _ => depthFiveMHNGQRepairs40) (chooseMHNGQRepairs 31940 (fun _ => depthFiveMHNGQRepairs41) (fun _ => depthFiveMHNGQRepairs42)))) (chooseMHNGQRepairs 36460 (chooseMHNGQRepairs 35626 (fun _ => depthFiveMHNGQRepairs43) (chooseMHNGQRepairs 35649 (fun _ => depthFiveMHNGQRepairs44) (fun _ => depthFiveMHNGQRepairs45))) (chooseMHNGQRepairs 39287 (chooseMHNGQRepairs 37881 (fun _ => depthFiveMHNGQRepairs46) (fun _ => depthFiveMHNGQRepairs47)) (chooseMHNGQRepairs 40031 (fun _ => depthFiveMHNGQRepairs48) (fun _ => depthFiveMHNGQRepairs49)))))))

theorem depthFiveMHNGQRepairs_checked (c : Fin 40320) :
    (depthFiveMHNGQRepairs c).all (CosetSolutionColumn.check depthFiveMHNGQUndo 20) = true :=
  (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs0_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs1_checked) (fun _ => depthFiveMHNGQRepairs2_checked))) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs3_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs4_checked) (fun _ => depthFiveMHNGQRepairs5_checked)))) (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs6_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs7_checked) (fun _ => depthFiveMHNGQRepairs8_checked))) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs9_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs10_checked) (fun _ => depthFiveMHNGQRepairs11_checked))))) (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs12_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs13_checked) (fun _ => depthFiveMHNGQRepairs14_checked))) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs15_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs16_checked) (fun _ => depthFiveMHNGQRepairs17_checked)))) (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs18_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs19_checked) (fun _ => depthFiveMHNGQRepairs20_checked))) (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs21_checked) (fun _ => depthFiveMHNGQRepairs22_checked)) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs23_checked) (fun _ => depthFiveMHNGQRepairs24_checked)))))) (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs25_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs26_checked) (fun _ => depthFiveMHNGQRepairs27_checked))) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs28_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs29_checked) (fun _ => depthFiveMHNGQRepairs30_checked)))) (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs31_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs32_checked) (fun _ => depthFiveMHNGQRepairs33_checked))) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs34_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs35_checked) (fun _ => depthFiveMHNGQRepairs36_checked))))) (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs37_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs38_checked) (fun _ => depthFiveMHNGQRepairs39_checked))) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs40_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs41_checked) (fun _ => depthFiveMHNGQRepairs42_checked)))) (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs43_checked) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs44_checked) (fun _ => depthFiveMHNGQRepairs45_checked))) (chooseMHNGQRepairs_checked (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs46_checked) (fun _ => depthFiveMHNGQRepairs47_checked)) (chooseMHNGQRepairs_checked (fun _ => depthFiveMHNGQRepairs48_checked) (fun _ => depthFiveMHNGQRepairs49_checked))))))) c

def depthFiveMHNGQHoles (c : Fin 40320) : List (Fin 40320) :=
  cosetSolutionEdges (depthFiveMHNGQRepairs c) c

theorem depthFiveMHNGQHoles_sound (c : Fin 40320) :
    CosetRowSound (eval action (depthFiveMHNGQBase.map turnAt)) 20 c
      (rawColumnHoleBits c (depthFiveMHNGQHoles c)) :=
  cosetSolutionEdges_sound depthFiveMHNGQUndo_correct (depthFiveMHNGQRepairs_checked c) c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
