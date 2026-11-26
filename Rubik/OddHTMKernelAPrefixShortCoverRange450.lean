module

public import Rubik.OddHTMKernelAPrefixShortCoverPart150
public import Rubik.OddHTMKernelAPrefixShortCoverPart151
public import Rubik.OddHTMKernelAPrefixShortCoverPart152
public import Rubik.OddHTMKernelAPrefixShortCoverPart153
public import Rubik.OddHTMKernelAPrefixShortCoverPart154
public import Rubik.OddHTMKernelAPrefixShortCoverPart155
public import Rubik.OddHTMKernelAPrefixShortCoverPart156
public import Rubik.OddHTMKernelAPrefixShortCoverPart157
public import Rubik.OddHTMKernelAPrefixShortCoverPart158
public import Rubik.OddHTMKernelAPrefixShortCoverPart159
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom450 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 465 then (if b.val < 457 then (if b.val < 453 then (if b.val < 451 then aPrefixShortBlock450 else (if b.val < 452 then aPrefixShortBlock451 else aPrefixShortBlock452)) else (if b.val < 455 then (if b.val < 454 then aPrefixShortBlock453 else aPrefixShortBlock454) else (if b.val < 456 then aPrefixShortBlock455 else aPrefixShortBlock456))) else (if b.val < 461 then (if b.val < 459 then (if b.val < 458 then aPrefixShortBlock457 else aPrefixShortBlock458) else (if b.val < 460 then aPrefixShortBlock459 else aPrefixShortBlock460)) else (if b.val < 463 then (if b.val < 462 then aPrefixShortBlock461 else aPrefixShortBlock462) else (if b.val < 464 then aPrefixShortBlock463 else aPrefixShortBlock464)))) else (if b.val < 472 then (if b.val < 468 then (if b.val < 466 then aPrefixShortBlock465 else (if b.val < 467 then aPrefixShortBlock466 else aPrefixShortBlock467)) else (if b.val < 470 then (if b.val < 469 then aPrefixShortBlock468 else aPrefixShortBlock469) else (if b.val < 471 then aPrefixShortBlock470 else aPrefixShortBlock471))) else (if b.val < 476 then (if b.val < 474 then (if b.val < 473 then aPrefixShortBlock472 else aPrefixShortBlock473) else (if b.val < 475 then aPrefixShortBlock474 else aPrefixShortBlock475)) else (if b.val < 478 then (if b.val < 477 then aPrefixShortBlock476 else aPrefixShortBlock477) else (if b.val < 479 then aPrefixShortBlock478 else aPrefixShortBlock479)))))

theorem aPrefixShortBlocksFrom450_checked (b : Fin 630) (lo : 450 ≤ b.val) (hi : b.val < 480) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom450 b) = true := by
  unfold aPrefixShortBlocksFrom450
  repeat' split
  · have equal : b = 450 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock450_checked
  · have equal : b = 451 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock451_checked
  · have equal : b = 452 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock452_checked
  · have equal : b = 453 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock453_checked
  · have equal : b = 454 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock454_checked
  · have equal : b = 455 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock455_checked
  · have equal : b = 456 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock456_checked
  · have equal : b = 457 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock457_checked
  · have equal : b = 458 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock458_checked
  · have equal : b = 459 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock459_checked
  · have equal : b = 460 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock460_checked
  · have equal : b = 461 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock461_checked
  · have equal : b = 462 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock462_checked
  · have equal : b = 463 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock463_checked
  · have equal : b = 464 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock464_checked
  · have equal : b = 465 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock465_checked
  · have equal : b = 466 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock466_checked
  · have equal : b = 467 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock467_checked
  · have equal : b = 468 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock468_checked
  · have equal : b = 469 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock469_checked
  · have equal : b = 470 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock470_checked
  · have equal : b = 471 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock471_checked
  · have equal : b = 472 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock472_checked
  · have equal : b = 473 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock473_checked
  · have equal : b = 474 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock474_checked
  · have equal : b = 475 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock475_checked
  · have equal : b = 476 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock476_checked
  · have equal : b = 477 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock477_checked
  · have equal : b = 478 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock478_checked
  · have equal : b = 479 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock479_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
