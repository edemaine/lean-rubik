module

public import Rubik.OddHTMKernelAPrefixShortCoverPart0
public import Rubik.OddHTMKernelAPrefixShortCoverPart1
public import Rubik.OddHTMKernelAPrefixShortCoverPart2
public import Rubik.OddHTMKernelAPrefixShortCoverPart3
public import Rubik.OddHTMKernelAPrefixShortCoverPart4
public import Rubik.OddHTMKernelAPrefixShortCoverPart5
public import Rubik.OddHTMKernelAPrefixShortCoverPart6
public import Rubik.OddHTMKernelAPrefixShortCoverPart7
public import Rubik.OddHTMKernelAPrefixShortCoverPart8
public import Rubik.OddHTMKernelAPrefixShortCoverPart9
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom0 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 15 then (if b.val < 7 then (if b.val < 3 then (if b.val < 1 then aPrefixShortBlock0 else (if b.val < 2 then aPrefixShortBlock1 else aPrefixShortBlock2)) else (if b.val < 5 then (if b.val < 4 then aPrefixShortBlock3 else aPrefixShortBlock4) else (if b.val < 6 then aPrefixShortBlock5 else aPrefixShortBlock6))) else (if b.val < 11 then (if b.val < 9 then (if b.val < 8 then aPrefixShortBlock7 else aPrefixShortBlock8) else (if b.val < 10 then aPrefixShortBlock9 else aPrefixShortBlock10)) else (if b.val < 13 then (if b.val < 12 then aPrefixShortBlock11 else aPrefixShortBlock12) else (if b.val < 14 then aPrefixShortBlock13 else aPrefixShortBlock14)))) else (if b.val < 22 then (if b.val < 18 then (if b.val < 16 then aPrefixShortBlock15 else (if b.val < 17 then aPrefixShortBlock16 else aPrefixShortBlock17)) else (if b.val < 20 then (if b.val < 19 then aPrefixShortBlock18 else aPrefixShortBlock19) else (if b.val < 21 then aPrefixShortBlock20 else aPrefixShortBlock21))) else (if b.val < 26 then (if b.val < 24 then (if b.val < 23 then aPrefixShortBlock22 else aPrefixShortBlock23) else (if b.val < 25 then aPrefixShortBlock24 else aPrefixShortBlock25)) else (if b.val < 28 then (if b.val < 27 then aPrefixShortBlock26 else aPrefixShortBlock27) else (if b.val < 29 then aPrefixShortBlock28 else aPrefixShortBlock29)))))

theorem aPrefixShortBlocksFrom0_checked (b : Fin 630) (lo : 0 ≤ b.val) (hi : b.val < 30) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom0 b) = true := by
  unfold aPrefixShortBlocksFrom0
  repeat' split
  · have equal : b = 0 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock0_checked
  · have equal : b = 1 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock1_checked
  · have equal : b = 2 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock2_checked
  · have equal : b = 3 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock3_checked
  · have equal : b = 4 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock4_checked
  · have equal : b = 5 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock5_checked
  · have equal : b = 6 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock6_checked
  · have equal : b = 7 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock7_checked
  · have equal : b = 8 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock8_checked
  · have equal : b = 9 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock9_checked
  · have equal : b = 10 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock10_checked
  · have equal : b = 11 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock11_checked
  · have equal : b = 12 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock12_checked
  · have equal : b = 13 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock13_checked
  · have equal : b = 14 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock14_checked
  · have equal : b = 15 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock15_checked
  · have equal : b = 16 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock16_checked
  · have equal : b = 17 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock17_checked
  · have equal : b = 18 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock18_checked
  · have equal : b = 19 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock19_checked
  · have equal : b = 20 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock20_checked
  · have equal : b = 21 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock21_checked
  · have equal : b = 22 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock22_checked
  · have equal : b = 23 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock23_checked
  · have equal : b = 24 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock24_checked
  · have equal : b = 25 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock25_checked
  · have equal : b = 26 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock26_checked
  · have equal : b = 27 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock27_checked
  · have equal : b = 28 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock28_checked
  · have equal : b = 29 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock29_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
