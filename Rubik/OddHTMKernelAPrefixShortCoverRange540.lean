module

public import Rubik.OddHTMKernelAPrefixShortCoverPart180
public import Rubik.OddHTMKernelAPrefixShortCoverPart181
public import Rubik.OddHTMKernelAPrefixShortCoverPart182
public import Rubik.OddHTMKernelAPrefixShortCoverPart183
public import Rubik.OddHTMKernelAPrefixShortCoverPart184
public import Rubik.OddHTMKernelAPrefixShortCoverPart185
public import Rubik.OddHTMKernelAPrefixShortCoverPart186
public import Rubik.OddHTMKernelAPrefixShortCoverPart187
public import Rubik.OddHTMKernelAPrefixShortCoverPart188
public import Rubik.OddHTMKernelAPrefixShortCoverPart189
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom540 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 555 then (if b.val < 547 then (if b.val < 543 then (if b.val < 541 then aPrefixShortBlock540 else (if b.val < 542 then aPrefixShortBlock541 else aPrefixShortBlock542)) else (if b.val < 545 then (if b.val < 544 then aPrefixShortBlock543 else aPrefixShortBlock544) else (if b.val < 546 then aPrefixShortBlock545 else aPrefixShortBlock546))) else (if b.val < 551 then (if b.val < 549 then (if b.val < 548 then aPrefixShortBlock547 else aPrefixShortBlock548) else (if b.val < 550 then aPrefixShortBlock549 else aPrefixShortBlock550)) else (if b.val < 553 then (if b.val < 552 then aPrefixShortBlock551 else aPrefixShortBlock552) else (if b.val < 554 then aPrefixShortBlock553 else aPrefixShortBlock554)))) else (if b.val < 562 then (if b.val < 558 then (if b.val < 556 then aPrefixShortBlock555 else (if b.val < 557 then aPrefixShortBlock556 else aPrefixShortBlock557)) else (if b.val < 560 then (if b.val < 559 then aPrefixShortBlock558 else aPrefixShortBlock559) else (if b.val < 561 then aPrefixShortBlock560 else aPrefixShortBlock561))) else (if b.val < 566 then (if b.val < 564 then (if b.val < 563 then aPrefixShortBlock562 else aPrefixShortBlock563) else (if b.val < 565 then aPrefixShortBlock564 else aPrefixShortBlock565)) else (if b.val < 568 then (if b.val < 567 then aPrefixShortBlock566 else aPrefixShortBlock567) else (if b.val < 569 then aPrefixShortBlock568 else aPrefixShortBlock569)))))

theorem aPrefixShortBlocksFrom540_checked (b : Fin 630) (lo : 540 ≤ b.val) (hi : b.val < 570) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom540 b) = true := by
  unfold aPrefixShortBlocksFrom540
  repeat' split
  · have equal : b = 540 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock540_checked
  · have equal : b = 541 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock541_checked
  · have equal : b = 542 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock542_checked
  · have equal : b = 543 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock543_checked
  · have equal : b = 544 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock544_checked
  · have equal : b = 545 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock545_checked
  · have equal : b = 546 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock546_checked
  · have equal : b = 547 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock547_checked
  · have equal : b = 548 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock548_checked
  · have equal : b = 549 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock549_checked
  · have equal : b = 550 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock550_checked
  · have equal : b = 551 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock551_checked
  · have equal : b = 552 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock552_checked
  · have equal : b = 553 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock553_checked
  · have equal : b = 554 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock554_checked
  · have equal : b = 555 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock555_checked
  · have equal : b = 556 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock556_checked
  · have equal : b = 557 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock557_checked
  · have equal : b = 558 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock558_checked
  · have equal : b = 559 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock559_checked
  · have equal : b = 560 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock560_checked
  · have equal : b = 561 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock561_checked
  · have equal : b = 562 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock562_checked
  · have equal : b = 563 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock563_checked
  · have equal : b = 564 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock564_checked
  · have equal : b = 565 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock565_checked
  · have equal : b = 566 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock566_checked
  · have equal : b = 567 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock567_checked
  · have equal : b = 568 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock568_checked
  · have equal : b = 569 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock569_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
