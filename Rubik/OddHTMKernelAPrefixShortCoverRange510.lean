module

public import Rubik.OddHTMKernelAPrefixShortCoverPart170
public import Rubik.OddHTMKernelAPrefixShortCoverPart171
public import Rubik.OddHTMKernelAPrefixShortCoverPart172
public import Rubik.OddHTMKernelAPrefixShortCoverPart173
public import Rubik.OddHTMKernelAPrefixShortCoverPart174
public import Rubik.OddHTMKernelAPrefixShortCoverPart175
public import Rubik.OddHTMKernelAPrefixShortCoverPart176
public import Rubik.OddHTMKernelAPrefixShortCoverPart177
public import Rubik.OddHTMKernelAPrefixShortCoverPart178
public import Rubik.OddHTMKernelAPrefixShortCoverPart179
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom510 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 525 then (if b.val < 517 then (if b.val < 513 then (if b.val < 511 then aPrefixShortBlock510 else (if b.val < 512 then aPrefixShortBlock511 else aPrefixShortBlock512)) else (if b.val < 515 then (if b.val < 514 then aPrefixShortBlock513 else aPrefixShortBlock514) else (if b.val < 516 then aPrefixShortBlock515 else aPrefixShortBlock516))) else (if b.val < 521 then (if b.val < 519 then (if b.val < 518 then aPrefixShortBlock517 else aPrefixShortBlock518) else (if b.val < 520 then aPrefixShortBlock519 else aPrefixShortBlock520)) else (if b.val < 523 then (if b.val < 522 then aPrefixShortBlock521 else aPrefixShortBlock522) else (if b.val < 524 then aPrefixShortBlock523 else aPrefixShortBlock524)))) else (if b.val < 532 then (if b.val < 528 then (if b.val < 526 then aPrefixShortBlock525 else (if b.val < 527 then aPrefixShortBlock526 else aPrefixShortBlock527)) else (if b.val < 530 then (if b.val < 529 then aPrefixShortBlock528 else aPrefixShortBlock529) else (if b.val < 531 then aPrefixShortBlock530 else aPrefixShortBlock531))) else (if b.val < 536 then (if b.val < 534 then (if b.val < 533 then aPrefixShortBlock532 else aPrefixShortBlock533) else (if b.val < 535 then aPrefixShortBlock534 else aPrefixShortBlock535)) else (if b.val < 538 then (if b.val < 537 then aPrefixShortBlock536 else aPrefixShortBlock537) else (if b.val < 539 then aPrefixShortBlock538 else aPrefixShortBlock539)))))

theorem aPrefixShortBlocksFrom510_checked (b : Fin 630) (lo : 510 ≤ b.val) (hi : b.val < 540) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom510 b) = true := by
  unfold aPrefixShortBlocksFrom510
  repeat' split
  · have equal : b = 510 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock510_checked
  · have equal : b = 511 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock511_checked
  · have equal : b = 512 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock512_checked
  · have equal : b = 513 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock513_checked
  · have equal : b = 514 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock514_checked
  · have equal : b = 515 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock515_checked
  · have equal : b = 516 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock516_checked
  · have equal : b = 517 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock517_checked
  · have equal : b = 518 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock518_checked
  · have equal : b = 519 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock519_checked
  · have equal : b = 520 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock520_checked
  · have equal : b = 521 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock521_checked
  · have equal : b = 522 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock522_checked
  · have equal : b = 523 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock523_checked
  · have equal : b = 524 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock524_checked
  · have equal : b = 525 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock525_checked
  · have equal : b = 526 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock526_checked
  · have equal : b = 527 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock527_checked
  · have equal : b = 528 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock528_checked
  · have equal : b = 529 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock529_checked
  · have equal : b = 530 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock530_checked
  · have equal : b = 531 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock531_checked
  · have equal : b = 532 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock532_checked
  · have equal : b = 533 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock533_checked
  · have equal : b = 534 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock534_checked
  · have equal : b = 535 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock535_checked
  · have equal : b = 536 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock536_checked
  · have equal : b = 537 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock537_checked
  · have equal : b = 538 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock538_checked
  · have equal : b = 539 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock539_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
