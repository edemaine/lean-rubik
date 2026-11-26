module

public import Rubik.OddHTMKernelAPrefixShortCoverPart160
public import Rubik.OddHTMKernelAPrefixShortCoverPart161
public import Rubik.OddHTMKernelAPrefixShortCoverPart162
public import Rubik.OddHTMKernelAPrefixShortCoverPart163
public import Rubik.OddHTMKernelAPrefixShortCoverPart164
public import Rubik.OddHTMKernelAPrefixShortCoverPart165
public import Rubik.OddHTMKernelAPrefixShortCoverPart166
public import Rubik.OddHTMKernelAPrefixShortCoverPart167
public import Rubik.OddHTMKernelAPrefixShortCoverPart168
public import Rubik.OddHTMKernelAPrefixShortCoverPart169
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom480 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 495 then (if b.val < 487 then (if b.val < 483 then (if b.val < 481 then aPrefixShortBlock480 else (if b.val < 482 then aPrefixShortBlock481 else aPrefixShortBlock482)) else (if b.val < 485 then (if b.val < 484 then aPrefixShortBlock483 else aPrefixShortBlock484) else (if b.val < 486 then aPrefixShortBlock485 else aPrefixShortBlock486))) else (if b.val < 491 then (if b.val < 489 then (if b.val < 488 then aPrefixShortBlock487 else aPrefixShortBlock488) else (if b.val < 490 then aPrefixShortBlock489 else aPrefixShortBlock490)) else (if b.val < 493 then (if b.val < 492 then aPrefixShortBlock491 else aPrefixShortBlock492) else (if b.val < 494 then aPrefixShortBlock493 else aPrefixShortBlock494)))) else (if b.val < 502 then (if b.val < 498 then (if b.val < 496 then aPrefixShortBlock495 else (if b.val < 497 then aPrefixShortBlock496 else aPrefixShortBlock497)) else (if b.val < 500 then (if b.val < 499 then aPrefixShortBlock498 else aPrefixShortBlock499) else (if b.val < 501 then aPrefixShortBlock500 else aPrefixShortBlock501))) else (if b.val < 506 then (if b.val < 504 then (if b.val < 503 then aPrefixShortBlock502 else aPrefixShortBlock503) else (if b.val < 505 then aPrefixShortBlock504 else aPrefixShortBlock505)) else (if b.val < 508 then (if b.val < 507 then aPrefixShortBlock506 else aPrefixShortBlock507) else (if b.val < 509 then aPrefixShortBlock508 else aPrefixShortBlock509)))))

theorem aPrefixShortBlocksFrom480_checked (b : Fin 630) (lo : 480 ≤ b.val) (hi : b.val < 510) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom480 b) = true := by
  unfold aPrefixShortBlocksFrom480
  repeat' split
  · have equal : b = 480 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock480_checked
  · have equal : b = 481 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock481_checked
  · have equal : b = 482 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock482_checked
  · have equal : b = 483 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock483_checked
  · have equal : b = 484 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock484_checked
  · have equal : b = 485 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock485_checked
  · have equal : b = 486 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock486_checked
  · have equal : b = 487 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock487_checked
  · have equal : b = 488 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock488_checked
  · have equal : b = 489 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock489_checked
  · have equal : b = 490 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock490_checked
  · have equal : b = 491 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock491_checked
  · have equal : b = 492 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock492_checked
  · have equal : b = 493 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock493_checked
  · have equal : b = 494 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock494_checked
  · have equal : b = 495 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock495_checked
  · have equal : b = 496 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock496_checked
  · have equal : b = 497 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock497_checked
  · have equal : b = 498 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock498_checked
  · have equal : b = 499 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock499_checked
  · have equal : b = 500 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock500_checked
  · have equal : b = 501 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock501_checked
  · have equal : b = 502 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock502_checked
  · have equal : b = 503 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock503_checked
  · have equal : b = 504 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock504_checked
  · have equal : b = 505 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock505_checked
  · have equal : b = 506 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock506_checked
  · have equal : b = 507 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock507_checked
  · have equal : b = 508 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock508_checked
  · have equal : b = 509 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock509_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
