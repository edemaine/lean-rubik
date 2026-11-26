module

public import Rubik.OddHTMKernelAPrefixShortCoverPart140
public import Rubik.OddHTMKernelAPrefixShortCoverPart141
public import Rubik.OddHTMKernelAPrefixShortCoverPart142
public import Rubik.OddHTMKernelAPrefixShortCoverPart143
public import Rubik.OddHTMKernelAPrefixShortCoverPart144
public import Rubik.OddHTMKernelAPrefixShortCoverPart145
public import Rubik.OddHTMKernelAPrefixShortCoverPart146
public import Rubik.OddHTMKernelAPrefixShortCoverPart147
public import Rubik.OddHTMKernelAPrefixShortCoverPart148
public import Rubik.OddHTMKernelAPrefixShortCoverPart149
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom420 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 435 then (if b.val < 427 then (if b.val < 423 then (if b.val < 421 then aPrefixShortBlock420 else (if b.val < 422 then aPrefixShortBlock421 else aPrefixShortBlock422)) else (if b.val < 425 then (if b.val < 424 then aPrefixShortBlock423 else aPrefixShortBlock424) else (if b.val < 426 then aPrefixShortBlock425 else aPrefixShortBlock426))) else (if b.val < 431 then (if b.val < 429 then (if b.val < 428 then aPrefixShortBlock427 else aPrefixShortBlock428) else (if b.val < 430 then aPrefixShortBlock429 else aPrefixShortBlock430)) else (if b.val < 433 then (if b.val < 432 then aPrefixShortBlock431 else aPrefixShortBlock432) else (if b.val < 434 then aPrefixShortBlock433 else aPrefixShortBlock434)))) else (if b.val < 442 then (if b.val < 438 then (if b.val < 436 then aPrefixShortBlock435 else (if b.val < 437 then aPrefixShortBlock436 else aPrefixShortBlock437)) else (if b.val < 440 then (if b.val < 439 then aPrefixShortBlock438 else aPrefixShortBlock439) else (if b.val < 441 then aPrefixShortBlock440 else aPrefixShortBlock441))) else (if b.val < 446 then (if b.val < 444 then (if b.val < 443 then aPrefixShortBlock442 else aPrefixShortBlock443) else (if b.val < 445 then aPrefixShortBlock444 else aPrefixShortBlock445)) else (if b.val < 448 then (if b.val < 447 then aPrefixShortBlock446 else aPrefixShortBlock447) else (if b.val < 449 then aPrefixShortBlock448 else aPrefixShortBlock449)))))

theorem aPrefixShortBlocksFrom420_checked (b : Fin 630) (lo : 420 ≤ b.val) (hi : b.val < 450) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom420 b) = true := by
  unfold aPrefixShortBlocksFrom420
  repeat' split
  · have equal : b = 420 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock420_checked
  · have equal : b = 421 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock421_checked
  · have equal : b = 422 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock422_checked
  · have equal : b = 423 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock423_checked
  · have equal : b = 424 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock424_checked
  · have equal : b = 425 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock425_checked
  · have equal : b = 426 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock426_checked
  · have equal : b = 427 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock427_checked
  · have equal : b = 428 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock428_checked
  · have equal : b = 429 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock429_checked
  · have equal : b = 430 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock430_checked
  · have equal : b = 431 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock431_checked
  · have equal : b = 432 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock432_checked
  · have equal : b = 433 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock433_checked
  · have equal : b = 434 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock434_checked
  · have equal : b = 435 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock435_checked
  · have equal : b = 436 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock436_checked
  · have equal : b = 437 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock437_checked
  · have equal : b = 438 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock438_checked
  · have equal : b = 439 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock439_checked
  · have equal : b = 440 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock440_checked
  · have equal : b = 441 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock441_checked
  · have equal : b = 442 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock442_checked
  · have equal : b = 443 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock443_checked
  · have equal : b = 444 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock444_checked
  · have equal : b = 445 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock445_checked
  · have equal : b = 446 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock446_checked
  · have equal : b = 447 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock447_checked
  · have equal : b = 448 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock448_checked
  · have equal : b = 449 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock449_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
