module

public import Rubik.OddHTMKernelAPrefixShortCoverPart130
public import Rubik.OddHTMKernelAPrefixShortCoverPart131
public import Rubik.OddHTMKernelAPrefixShortCoverPart132
public import Rubik.OddHTMKernelAPrefixShortCoverPart133
public import Rubik.OddHTMKernelAPrefixShortCoverPart134
public import Rubik.OddHTMKernelAPrefixShortCoverPart135
public import Rubik.OddHTMKernelAPrefixShortCoverPart136
public import Rubik.OddHTMKernelAPrefixShortCoverPart137
public import Rubik.OddHTMKernelAPrefixShortCoverPart138
public import Rubik.OddHTMKernelAPrefixShortCoverPart139
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom390 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 405 then (if b.val < 397 then (if b.val < 393 then (if b.val < 391 then aPrefixShortBlock390 else (if b.val < 392 then aPrefixShortBlock391 else aPrefixShortBlock392)) else (if b.val < 395 then (if b.val < 394 then aPrefixShortBlock393 else aPrefixShortBlock394) else (if b.val < 396 then aPrefixShortBlock395 else aPrefixShortBlock396))) else (if b.val < 401 then (if b.val < 399 then (if b.val < 398 then aPrefixShortBlock397 else aPrefixShortBlock398) else (if b.val < 400 then aPrefixShortBlock399 else aPrefixShortBlock400)) else (if b.val < 403 then (if b.val < 402 then aPrefixShortBlock401 else aPrefixShortBlock402) else (if b.val < 404 then aPrefixShortBlock403 else aPrefixShortBlock404)))) else (if b.val < 412 then (if b.val < 408 then (if b.val < 406 then aPrefixShortBlock405 else (if b.val < 407 then aPrefixShortBlock406 else aPrefixShortBlock407)) else (if b.val < 410 then (if b.val < 409 then aPrefixShortBlock408 else aPrefixShortBlock409) else (if b.val < 411 then aPrefixShortBlock410 else aPrefixShortBlock411))) else (if b.val < 416 then (if b.val < 414 then (if b.val < 413 then aPrefixShortBlock412 else aPrefixShortBlock413) else (if b.val < 415 then aPrefixShortBlock414 else aPrefixShortBlock415)) else (if b.val < 418 then (if b.val < 417 then aPrefixShortBlock416 else aPrefixShortBlock417) else (if b.val < 419 then aPrefixShortBlock418 else aPrefixShortBlock419)))))

theorem aPrefixShortBlocksFrom390_checked (b : Fin 630) (lo : 390 ≤ b.val) (hi : b.val < 420) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom390 b) = true := by
  unfold aPrefixShortBlocksFrom390
  repeat' split
  · have equal : b = 390 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock390_checked
  · have equal : b = 391 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock391_checked
  · have equal : b = 392 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock392_checked
  · have equal : b = 393 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock393_checked
  · have equal : b = 394 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock394_checked
  · have equal : b = 395 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock395_checked
  · have equal : b = 396 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock396_checked
  · have equal : b = 397 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock397_checked
  · have equal : b = 398 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock398_checked
  · have equal : b = 399 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock399_checked
  · have equal : b = 400 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock400_checked
  · have equal : b = 401 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock401_checked
  · have equal : b = 402 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock402_checked
  · have equal : b = 403 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock403_checked
  · have equal : b = 404 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock404_checked
  · have equal : b = 405 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock405_checked
  · have equal : b = 406 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock406_checked
  · have equal : b = 407 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock407_checked
  · have equal : b = 408 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock408_checked
  · have equal : b = 409 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock409_checked
  · have equal : b = 410 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock410_checked
  · have equal : b = 411 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock411_checked
  · have equal : b = 412 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock412_checked
  · have equal : b = 413 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock413_checked
  · have equal : b = 414 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock414_checked
  · have equal : b = 415 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock415_checked
  · have equal : b = 416 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock416_checked
  · have equal : b = 417 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock417_checked
  · have equal : b = 418 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock418_checked
  · have equal : b = 419 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock419_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
