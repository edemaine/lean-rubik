module

public import Rubik.OddHTMKernelAPrefixShortCoverPart200
public import Rubik.OddHTMKernelAPrefixShortCoverPart201
public import Rubik.OddHTMKernelAPrefixShortCoverPart202
public import Rubik.OddHTMKernelAPrefixShortCoverPart203
public import Rubik.OddHTMKernelAPrefixShortCoverPart204
public import Rubik.OddHTMKernelAPrefixShortCoverPart205
public import Rubik.OddHTMKernelAPrefixShortCoverPart206
public import Rubik.OddHTMKernelAPrefixShortCoverPart207
public import Rubik.OddHTMKernelAPrefixShortCoverPart208
public import Rubik.OddHTMKernelAPrefixShortCoverPart209
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom600 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 615 then (if b.val < 607 then (if b.val < 603 then (if b.val < 601 then aPrefixShortBlock600 else (if b.val < 602 then aPrefixShortBlock601 else aPrefixShortBlock602)) else (if b.val < 605 then (if b.val < 604 then aPrefixShortBlock603 else aPrefixShortBlock604) else (if b.val < 606 then aPrefixShortBlock605 else aPrefixShortBlock606))) else (if b.val < 611 then (if b.val < 609 then (if b.val < 608 then aPrefixShortBlock607 else aPrefixShortBlock608) else (if b.val < 610 then aPrefixShortBlock609 else aPrefixShortBlock610)) else (if b.val < 613 then (if b.val < 612 then aPrefixShortBlock611 else aPrefixShortBlock612) else (if b.val < 614 then aPrefixShortBlock613 else aPrefixShortBlock614)))) else (if b.val < 622 then (if b.val < 618 then (if b.val < 616 then aPrefixShortBlock615 else (if b.val < 617 then aPrefixShortBlock616 else aPrefixShortBlock617)) else (if b.val < 620 then (if b.val < 619 then aPrefixShortBlock618 else aPrefixShortBlock619) else (if b.val < 621 then aPrefixShortBlock620 else aPrefixShortBlock621))) else (if b.val < 626 then (if b.val < 624 then (if b.val < 623 then aPrefixShortBlock622 else aPrefixShortBlock623) else (if b.val < 625 then aPrefixShortBlock624 else aPrefixShortBlock625)) else (if b.val < 628 then (if b.val < 627 then aPrefixShortBlock626 else aPrefixShortBlock627) else (if b.val < 629 then aPrefixShortBlock628 else aPrefixShortBlock629)))))

theorem aPrefixShortBlocksFrom600_checked (b : Fin 630) (lo : 600 ≤ b.val) (hi : b.val < 630) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom600 b) = true := by
  unfold aPrefixShortBlocksFrom600
  repeat' split
  · have equal : b = 600 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock600_checked
  · have equal : b = 601 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock601_checked
  · have equal : b = 602 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock602_checked
  · have equal : b = 603 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock603_checked
  · have equal : b = 604 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock604_checked
  · have equal : b = 605 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock605_checked
  · have equal : b = 606 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock606_checked
  · have equal : b = 607 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock607_checked
  · have equal : b = 608 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock608_checked
  · have equal : b = 609 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock609_checked
  · have equal : b = 610 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock610_checked
  · have equal : b = 611 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock611_checked
  · have equal : b = 612 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock612_checked
  · have equal : b = 613 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock613_checked
  · have equal : b = 614 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock614_checked
  · have equal : b = 615 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock615_checked
  · have equal : b = 616 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock616_checked
  · have equal : b = 617 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock617_checked
  · have equal : b = 618 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock618_checked
  · have equal : b = 619 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock619_checked
  · have equal : b = 620 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock620_checked
  · have equal : b = 621 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock621_checked
  · have equal : b = 622 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock622_checked
  · have equal : b = 623 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock623_checked
  · have equal : b = 624 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock624_checked
  · have equal : b = 625 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock625_checked
  · have equal : b = 626 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock626_checked
  · have equal : b = 627 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock627_checked
  · have equal : b = 628 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock628_checked
  · have equal : b = 629 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock629_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
