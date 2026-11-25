module

public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart0
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart1
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart2
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart3
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart4
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart5
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart6
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart7
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart8
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart9
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart10
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart11
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart12
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart13
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart14
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart15
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart16
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart17
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart18
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart19
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart20
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart21
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart22
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart23
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart24
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart25
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart26
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart27
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart28
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart29
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart30
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart31
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart32
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart33
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart34
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart35
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart36
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart37
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart38
public import Rubik.OddHTMKernelDepthFiveADMHKRepairPart39
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveADMHKRepairs : Fin 40320 → List CosetSolutionColumn :=
  (chooseADMHKRepairs 22456 (chooseADMHKRepairs 11543 (chooseADMHKRepairs 5171 (chooseADMHKRepairs 2180 (chooseADMHKRepairs 1388 (fun _ => depthFiveADMHKRepairs0) (fun _ => depthFiveADMHKRepairs1)) (chooseADMHKRepairs 2832 (fun _ => depthFiveADMHKRepairs2) (chooseADMHKRepairs 4370 (fun _ => depthFiveADMHKRepairs3) (fun _ => depthFiveADMHKRepairs4)))) (chooseADMHKRepairs 8056 (chooseADMHKRepairs 6707 (fun _ => depthFiveADMHKRepairs5) (fun _ => depthFiveADMHKRepairs6)) (chooseADMHKRepairs 8517 (fun _ => depthFiveADMHKRepairs7) (chooseADMHKRepairs 9203 (fun _ => depthFiveADMHKRepairs8) (fun _ => depthFiveADMHKRepairs9))))) (chooseADMHKRepairs 15888 (chooseADMHKRepairs 13759 (chooseADMHKRepairs 11991 (fun _ => depthFiveADMHKRepairs10) (fun _ => depthFiveADMHKRepairs11)) (chooseADMHKRepairs 14073 (fun _ => depthFiveADMHKRepairs12) (chooseADMHKRepairs 15452 (fun _ => depthFiveADMHKRepairs13) (fun _ => depthFiveADMHKRepairs14)))) (chooseADMHKRepairs 17610 (chooseADMHKRepairs 16100 (fun _ => depthFiveADMHKRepairs15) (fun _ => depthFiveADMHKRepairs16)) (chooseADMHKRepairs 19685 (fun _ => depthFiveADMHKRepairs17) (chooseADMHKRepairs 21784 (fun _ => depthFiveADMHKRepairs18) (fun _ => depthFiveADMHKRepairs19)))))) (chooseADMHKRepairs 32640 (chooseADMHKRepairs 26570 (chooseADMHKRepairs 23609 (chooseADMHKRepairs 23257 (fun _ => depthFiveADMHKRepairs20) (fun _ => depthFiveADMHKRepairs21)) (chooseADMHKRepairs 24635 (fun _ => depthFiveADMHKRepairs22) (chooseADMHKRepairs 25290 (fun _ => depthFiveADMHKRepairs23) (fun _ => depthFiveADMHKRepairs24)))) (chooseADMHKRepairs 29568 (chooseADMHKRepairs 27452 (fun _ => depthFiveADMHKRepairs25) (fun _ => depthFiveADMHKRepairs26)) (chooseADMHKRepairs 30330 (fun _ => depthFiveADMHKRepairs27) (chooseADMHKRepairs 31030 (fun _ => depthFiveADMHKRepairs28) (fun _ => depthFiveADMHKRepairs29))))) (chooseADMHKRepairs 37336 (chooseADMHKRepairs 34890 (chooseADMHKRepairs 34422 (fun _ => depthFiveADMHKRepairs30) (fun _ => depthFiveADMHKRepairs31)) (chooseADMHKRepairs 35226 (fun _ => depthFiveADMHKRepairs32) (chooseADMHKRepairs 37127 (fun _ => depthFiveADMHKRepairs33) (fun _ => depthFiveADMHKRepairs34)))) (chooseADMHKRepairs 39335 (chooseADMHKRepairs 38868 (fun _ => depthFiveADMHKRepairs35) (fun _ => depthFiveADMHKRepairs36)) (chooseADMHKRepairs 39564 (fun _ => depthFiveADMHKRepairs37) (chooseADMHKRepairs 40023 (fun _ => depthFiveADMHKRepairs38) (fun _ => depthFiveADMHKRepairs39)))))))

theorem depthFiveADMHKRepairs_checked (c : Fin 40320) :
    (depthFiveADMHKRepairs c).all (CosetSolutionColumn.check depthFiveADMHKUndo 20) = true :=
  (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs0_checked) (fun _ => depthFiveADMHKRepairs1_checked)) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs2_checked) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs3_checked) (fun _ => depthFiveADMHKRepairs4_checked)))) (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs5_checked) (fun _ => depthFiveADMHKRepairs6_checked)) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs7_checked) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs8_checked) (fun _ => depthFiveADMHKRepairs9_checked))))) (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs10_checked) (fun _ => depthFiveADMHKRepairs11_checked)) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs12_checked) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs13_checked) (fun _ => depthFiveADMHKRepairs14_checked)))) (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs15_checked) (fun _ => depthFiveADMHKRepairs16_checked)) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs17_checked) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs18_checked) (fun _ => depthFiveADMHKRepairs19_checked)))))) (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs20_checked) (fun _ => depthFiveADMHKRepairs21_checked)) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs22_checked) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs23_checked) (fun _ => depthFiveADMHKRepairs24_checked)))) (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs25_checked) (fun _ => depthFiveADMHKRepairs26_checked)) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs27_checked) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs28_checked) (fun _ => depthFiveADMHKRepairs29_checked))))) (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs30_checked) (fun _ => depthFiveADMHKRepairs31_checked)) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs32_checked) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs33_checked) (fun _ => depthFiveADMHKRepairs34_checked)))) (chooseADMHKRepairs_checked (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs35_checked) (fun _ => depthFiveADMHKRepairs36_checked)) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs37_checked) (chooseADMHKRepairs_checked (fun _ => depthFiveADMHKRepairs38_checked) (fun _ => depthFiveADMHKRepairs39_checked))))))) c

def depthFiveADMHKHoles (c : Fin 40320) : List (Fin 40320) :=
  cosetSolutionEdges (depthFiveADMHKRepairs c) c

theorem depthFiveADMHKHoles_sound (c : Fin 40320) :
    CosetRowSound (eval action (depthFiveADMHKBase.map turnAt)) 20 c
      (rawColumnHoleBits c (depthFiveADMHKHoles c)) :=
  cosetSolutionEdges_sound depthFiveADMHKUndo_correct (depthFiveADMHKRepairs_checked c) c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
