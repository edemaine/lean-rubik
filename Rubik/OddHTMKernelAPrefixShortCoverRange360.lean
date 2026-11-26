module

public import Rubik.OddHTMKernelAPrefixShortCoverPart120
public import Rubik.OddHTMKernelAPrefixShortCoverPart121
public import Rubik.OddHTMKernelAPrefixShortCoverPart122
public import Rubik.OddHTMKernelAPrefixShortCoverPart123
public import Rubik.OddHTMKernelAPrefixShortCoverPart124
public import Rubik.OddHTMKernelAPrefixShortCoverPart125
public import Rubik.OddHTMKernelAPrefixShortCoverPart126
public import Rubik.OddHTMKernelAPrefixShortCoverPart127
public import Rubik.OddHTMKernelAPrefixShortCoverPart128
public import Rubik.OddHTMKernelAPrefixShortCoverPart129
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom360 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 375 then (if b.val < 367 then (if b.val < 363 then (if b.val < 361 then aPrefixShortBlock360 else (if b.val < 362 then aPrefixShortBlock361 else aPrefixShortBlock362)) else (if b.val < 365 then (if b.val < 364 then aPrefixShortBlock363 else aPrefixShortBlock364) else (if b.val < 366 then aPrefixShortBlock365 else aPrefixShortBlock366))) else (if b.val < 371 then (if b.val < 369 then (if b.val < 368 then aPrefixShortBlock367 else aPrefixShortBlock368) else (if b.val < 370 then aPrefixShortBlock369 else aPrefixShortBlock370)) else (if b.val < 373 then (if b.val < 372 then aPrefixShortBlock371 else aPrefixShortBlock372) else (if b.val < 374 then aPrefixShortBlock373 else aPrefixShortBlock374)))) else (if b.val < 382 then (if b.val < 378 then (if b.val < 376 then aPrefixShortBlock375 else (if b.val < 377 then aPrefixShortBlock376 else aPrefixShortBlock377)) else (if b.val < 380 then (if b.val < 379 then aPrefixShortBlock378 else aPrefixShortBlock379) else (if b.val < 381 then aPrefixShortBlock380 else aPrefixShortBlock381))) else (if b.val < 386 then (if b.val < 384 then (if b.val < 383 then aPrefixShortBlock382 else aPrefixShortBlock383) else (if b.val < 385 then aPrefixShortBlock384 else aPrefixShortBlock385)) else (if b.val < 388 then (if b.val < 387 then aPrefixShortBlock386 else aPrefixShortBlock387) else (if b.val < 389 then aPrefixShortBlock388 else aPrefixShortBlock389)))))

theorem aPrefixShortBlocksFrom360_checked (b : Fin 630) (lo : 360 ≤ b.val) (hi : b.val < 390) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom360 b) = true := by
  unfold aPrefixShortBlocksFrom360
  repeat' split
  · have equal : b = 360 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock360_checked
  · have equal : b = 361 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock361_checked
  · have equal : b = 362 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock362_checked
  · have equal : b = 363 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock363_checked
  · have equal : b = 364 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock364_checked
  · have equal : b = 365 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock365_checked
  · have equal : b = 366 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock366_checked
  · have equal : b = 367 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock367_checked
  · have equal : b = 368 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock368_checked
  · have equal : b = 369 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock369_checked
  · have equal : b = 370 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock370_checked
  · have equal : b = 371 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock371_checked
  · have equal : b = 372 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock372_checked
  · have equal : b = 373 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock373_checked
  · have equal : b = 374 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock374_checked
  · have equal : b = 375 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock375_checked
  · have equal : b = 376 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock376_checked
  · have equal : b = 377 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock377_checked
  · have equal : b = 378 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock378_checked
  · have equal : b = 379 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock379_checked
  · have equal : b = 380 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock380_checked
  · have equal : b = 381 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock381_checked
  · have equal : b = 382 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock382_checked
  · have equal : b = 383 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock383_checked
  · have equal : b = 384 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock384_checked
  · have equal : b = 385 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock385_checked
  · have equal : b = 386 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock386_checked
  · have equal : b = 387 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock387_checked
  · have equal : b = 388 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock388_checked
  · have equal : b = 389 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock389_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
