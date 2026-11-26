module

public import Rubik.OddHTMKernelAPrefixShortCoverPart190
public import Rubik.OddHTMKernelAPrefixShortCoverPart191
public import Rubik.OddHTMKernelAPrefixShortCoverPart192
public import Rubik.OddHTMKernelAPrefixShortCoverPart193
public import Rubik.OddHTMKernelAPrefixShortCoverPart194
public import Rubik.OddHTMKernelAPrefixShortCoverPart195
public import Rubik.OddHTMKernelAPrefixShortCoverPart196
public import Rubik.OddHTMKernelAPrefixShortCoverPart197
public import Rubik.OddHTMKernelAPrefixShortCoverPart198
public import Rubik.OddHTMKernelAPrefixShortCoverPart199
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom570 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 585 then (if b.val < 577 then (if b.val < 573 then (if b.val < 571 then aPrefixShortBlock570 else (if b.val < 572 then aPrefixShortBlock571 else aPrefixShortBlock572)) else (if b.val < 575 then (if b.val < 574 then aPrefixShortBlock573 else aPrefixShortBlock574) else (if b.val < 576 then aPrefixShortBlock575 else aPrefixShortBlock576))) else (if b.val < 581 then (if b.val < 579 then (if b.val < 578 then aPrefixShortBlock577 else aPrefixShortBlock578) else (if b.val < 580 then aPrefixShortBlock579 else aPrefixShortBlock580)) else (if b.val < 583 then (if b.val < 582 then aPrefixShortBlock581 else aPrefixShortBlock582) else (if b.val < 584 then aPrefixShortBlock583 else aPrefixShortBlock584)))) else (if b.val < 592 then (if b.val < 588 then (if b.val < 586 then aPrefixShortBlock585 else (if b.val < 587 then aPrefixShortBlock586 else aPrefixShortBlock587)) else (if b.val < 590 then (if b.val < 589 then aPrefixShortBlock588 else aPrefixShortBlock589) else (if b.val < 591 then aPrefixShortBlock590 else aPrefixShortBlock591))) else (if b.val < 596 then (if b.val < 594 then (if b.val < 593 then aPrefixShortBlock592 else aPrefixShortBlock593) else (if b.val < 595 then aPrefixShortBlock594 else aPrefixShortBlock595)) else (if b.val < 598 then (if b.val < 597 then aPrefixShortBlock596 else aPrefixShortBlock597) else (if b.val < 599 then aPrefixShortBlock598 else aPrefixShortBlock599)))))

theorem aPrefixShortBlocksFrom570_checked (b : Fin 630) (lo : 570 ≤ b.val) (hi : b.val < 600) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom570 b) = true := by
  unfold aPrefixShortBlocksFrom570
  repeat' split
  · have equal : b = 570 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock570_checked
  · have equal : b = 571 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock571_checked
  · have equal : b = 572 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock572_checked
  · have equal : b = 573 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock573_checked
  · have equal : b = 574 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock574_checked
  · have equal : b = 575 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock575_checked
  · have equal : b = 576 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock576_checked
  · have equal : b = 577 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock577_checked
  · have equal : b = 578 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock578_checked
  · have equal : b = 579 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock579_checked
  · have equal : b = 580 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock580_checked
  · have equal : b = 581 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock581_checked
  · have equal : b = 582 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock582_checked
  · have equal : b = 583 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock583_checked
  · have equal : b = 584 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock584_checked
  · have equal : b = 585 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock585_checked
  · have equal : b = 586 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock586_checked
  · have equal : b = 587 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock587_checked
  · have equal : b = 588 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock588_checked
  · have equal : b = 589 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock589_checked
  · have equal : b = 590 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock590_checked
  · have equal : b = 591 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock591_checked
  · have equal : b = 592 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock592_checked
  · have equal : b = 593 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock593_checked
  · have equal : b = 594 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock594_checked
  · have equal : b = 595 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock595_checked
  · have equal : b = 596 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock596_checked
  · have equal : b = 597 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock597_checked
  · have equal : b = 598 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock598_checked
  · have equal : b = 599 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock599_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
