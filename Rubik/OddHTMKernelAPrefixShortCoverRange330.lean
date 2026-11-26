module

public import Rubik.OddHTMKernelAPrefixShortCoverPart110
public import Rubik.OddHTMKernelAPrefixShortCoverPart111
public import Rubik.OddHTMKernelAPrefixShortCoverPart112
public import Rubik.OddHTMKernelAPrefixShortCoverPart113
public import Rubik.OddHTMKernelAPrefixShortCoverPart114
public import Rubik.OddHTMKernelAPrefixShortCoverPart115
public import Rubik.OddHTMKernelAPrefixShortCoverPart116
public import Rubik.OddHTMKernelAPrefixShortCoverPart117
public import Rubik.OddHTMKernelAPrefixShortCoverPart118
public import Rubik.OddHTMKernelAPrefixShortCoverPart119
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom330 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 345 then (if b.val < 337 then (if b.val < 333 then (if b.val < 331 then aPrefixShortBlock330 else (if b.val < 332 then aPrefixShortBlock331 else aPrefixShortBlock332)) else (if b.val < 335 then (if b.val < 334 then aPrefixShortBlock333 else aPrefixShortBlock334) else (if b.val < 336 then aPrefixShortBlock335 else aPrefixShortBlock336))) else (if b.val < 341 then (if b.val < 339 then (if b.val < 338 then aPrefixShortBlock337 else aPrefixShortBlock338) else (if b.val < 340 then aPrefixShortBlock339 else aPrefixShortBlock340)) else (if b.val < 343 then (if b.val < 342 then aPrefixShortBlock341 else aPrefixShortBlock342) else (if b.val < 344 then aPrefixShortBlock343 else aPrefixShortBlock344)))) else (if b.val < 352 then (if b.val < 348 then (if b.val < 346 then aPrefixShortBlock345 else (if b.val < 347 then aPrefixShortBlock346 else aPrefixShortBlock347)) else (if b.val < 350 then (if b.val < 349 then aPrefixShortBlock348 else aPrefixShortBlock349) else (if b.val < 351 then aPrefixShortBlock350 else aPrefixShortBlock351))) else (if b.val < 356 then (if b.val < 354 then (if b.val < 353 then aPrefixShortBlock352 else aPrefixShortBlock353) else (if b.val < 355 then aPrefixShortBlock354 else aPrefixShortBlock355)) else (if b.val < 358 then (if b.val < 357 then aPrefixShortBlock356 else aPrefixShortBlock357) else (if b.val < 359 then aPrefixShortBlock358 else aPrefixShortBlock359)))))

theorem aPrefixShortBlocksFrom330_checked (b : Fin 630) (lo : 330 ≤ b.val) (hi : b.val < 360) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom330 b) = true := by
  unfold aPrefixShortBlocksFrom330
  repeat' split
  · have equal : b = 330 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock330_checked
  · have equal : b = 331 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock331_checked
  · have equal : b = 332 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock332_checked
  · have equal : b = 333 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock333_checked
  · have equal : b = 334 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock334_checked
  · have equal : b = 335 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock335_checked
  · have equal : b = 336 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock336_checked
  · have equal : b = 337 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock337_checked
  · have equal : b = 338 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock338_checked
  · have equal : b = 339 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock339_checked
  · have equal : b = 340 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock340_checked
  · have equal : b = 341 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock341_checked
  · have equal : b = 342 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock342_checked
  · have equal : b = 343 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock343_checked
  · have equal : b = 344 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock344_checked
  · have equal : b = 345 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock345_checked
  · have equal : b = 346 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock346_checked
  · have equal : b = 347 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock347_checked
  · have equal : b = 348 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock348_checked
  · have equal : b = 349 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock349_checked
  · have equal : b = 350 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock350_checked
  · have equal : b = 351 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock351_checked
  · have equal : b = 352 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock352_checked
  · have equal : b = 353 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock353_checked
  · have equal : b = 354 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock354_checked
  · have equal : b = 355 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock355_checked
  · have equal : b = 356 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock356_checked
  · have equal : b = 357 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock357_checked
  · have equal : b = 358 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock358_checked
  · have equal : b = 359 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock359_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
