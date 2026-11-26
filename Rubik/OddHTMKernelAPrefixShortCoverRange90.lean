module

public import Rubik.OddHTMKernelAPrefixShortCoverPart30
public import Rubik.OddHTMKernelAPrefixShortCoverPart31
public import Rubik.OddHTMKernelAPrefixShortCoverPart32
public import Rubik.OddHTMKernelAPrefixShortCoverPart33
public import Rubik.OddHTMKernelAPrefixShortCoverPart34
public import Rubik.OddHTMKernelAPrefixShortCoverPart35
public import Rubik.OddHTMKernelAPrefixShortCoverPart36
public import Rubik.OddHTMKernelAPrefixShortCoverPart37
public import Rubik.OddHTMKernelAPrefixShortCoverPart38
public import Rubik.OddHTMKernelAPrefixShortCoverPart39
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom90 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 105 then (if b.val < 97 then (if b.val < 93 then (if b.val < 91 then aPrefixShortBlock90 else (if b.val < 92 then aPrefixShortBlock91 else aPrefixShortBlock92)) else (if b.val < 95 then (if b.val < 94 then aPrefixShortBlock93 else aPrefixShortBlock94) else (if b.val < 96 then aPrefixShortBlock95 else aPrefixShortBlock96))) else (if b.val < 101 then (if b.val < 99 then (if b.val < 98 then aPrefixShortBlock97 else aPrefixShortBlock98) else (if b.val < 100 then aPrefixShortBlock99 else aPrefixShortBlock100)) else (if b.val < 103 then (if b.val < 102 then aPrefixShortBlock101 else aPrefixShortBlock102) else (if b.val < 104 then aPrefixShortBlock103 else aPrefixShortBlock104)))) else (if b.val < 112 then (if b.val < 108 then (if b.val < 106 then aPrefixShortBlock105 else (if b.val < 107 then aPrefixShortBlock106 else aPrefixShortBlock107)) else (if b.val < 110 then (if b.val < 109 then aPrefixShortBlock108 else aPrefixShortBlock109) else (if b.val < 111 then aPrefixShortBlock110 else aPrefixShortBlock111))) else (if b.val < 116 then (if b.val < 114 then (if b.val < 113 then aPrefixShortBlock112 else aPrefixShortBlock113) else (if b.val < 115 then aPrefixShortBlock114 else aPrefixShortBlock115)) else (if b.val < 118 then (if b.val < 117 then aPrefixShortBlock116 else aPrefixShortBlock117) else (if b.val < 119 then aPrefixShortBlock118 else aPrefixShortBlock119)))))

theorem aPrefixShortBlocksFrom90_checked (b : Fin 630) (lo : 90 ≤ b.val) (hi : b.val < 120) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom90 b) = true := by
  unfold aPrefixShortBlocksFrom90
  repeat' split
  · have equal : b = 90 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock90_checked
  · have equal : b = 91 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock91_checked
  · have equal : b = 92 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock92_checked
  · have equal : b = 93 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock93_checked
  · have equal : b = 94 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock94_checked
  · have equal : b = 95 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock95_checked
  · have equal : b = 96 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock96_checked
  · have equal : b = 97 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock97_checked
  · have equal : b = 98 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock98_checked
  · have equal : b = 99 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock99_checked
  · have equal : b = 100 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock100_checked
  · have equal : b = 101 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock101_checked
  · have equal : b = 102 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock102_checked
  · have equal : b = 103 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock103_checked
  · have equal : b = 104 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock104_checked
  · have equal : b = 105 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock105_checked
  · have equal : b = 106 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock106_checked
  · have equal : b = 107 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock107_checked
  · have equal : b = 108 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock108_checked
  · have equal : b = 109 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock109_checked
  · have equal : b = 110 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock110_checked
  · have equal : b = 111 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock111_checked
  · have equal : b = 112 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock112_checked
  · have equal : b = 113 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock113_checked
  · have equal : b = 114 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock114_checked
  · have equal : b = 115 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock115_checked
  · have equal : b = 116 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock116_checked
  · have equal : b = 117 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock117_checked
  · have equal : b = 118 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock118_checked
  · have equal : b = 119 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock119_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
