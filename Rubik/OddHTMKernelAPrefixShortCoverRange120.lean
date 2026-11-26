module

public import Rubik.OddHTMKernelAPrefixShortCoverPart40
public import Rubik.OddHTMKernelAPrefixShortCoverPart41
public import Rubik.OddHTMKernelAPrefixShortCoverPart42
public import Rubik.OddHTMKernelAPrefixShortCoverPart43
public import Rubik.OddHTMKernelAPrefixShortCoverPart44
public import Rubik.OddHTMKernelAPrefixShortCoverPart45
public import Rubik.OddHTMKernelAPrefixShortCoverPart46
public import Rubik.OddHTMKernelAPrefixShortCoverPart47
public import Rubik.OddHTMKernelAPrefixShortCoverPart48
public import Rubik.OddHTMKernelAPrefixShortCoverPart49
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom120 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 135 then (if b.val < 127 then (if b.val < 123 then (if b.val < 121 then aPrefixShortBlock120 else (if b.val < 122 then aPrefixShortBlock121 else aPrefixShortBlock122)) else (if b.val < 125 then (if b.val < 124 then aPrefixShortBlock123 else aPrefixShortBlock124) else (if b.val < 126 then aPrefixShortBlock125 else aPrefixShortBlock126))) else (if b.val < 131 then (if b.val < 129 then (if b.val < 128 then aPrefixShortBlock127 else aPrefixShortBlock128) else (if b.val < 130 then aPrefixShortBlock129 else aPrefixShortBlock130)) else (if b.val < 133 then (if b.val < 132 then aPrefixShortBlock131 else aPrefixShortBlock132) else (if b.val < 134 then aPrefixShortBlock133 else aPrefixShortBlock134)))) else (if b.val < 142 then (if b.val < 138 then (if b.val < 136 then aPrefixShortBlock135 else (if b.val < 137 then aPrefixShortBlock136 else aPrefixShortBlock137)) else (if b.val < 140 then (if b.val < 139 then aPrefixShortBlock138 else aPrefixShortBlock139) else (if b.val < 141 then aPrefixShortBlock140 else aPrefixShortBlock141))) else (if b.val < 146 then (if b.val < 144 then (if b.val < 143 then aPrefixShortBlock142 else aPrefixShortBlock143) else (if b.val < 145 then aPrefixShortBlock144 else aPrefixShortBlock145)) else (if b.val < 148 then (if b.val < 147 then aPrefixShortBlock146 else aPrefixShortBlock147) else (if b.val < 149 then aPrefixShortBlock148 else aPrefixShortBlock149)))))

theorem aPrefixShortBlocksFrom120_checked (b : Fin 630) (lo : 120 ≤ b.val) (hi : b.val < 150) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom120 b) = true := by
  unfold aPrefixShortBlocksFrom120
  repeat' split
  · have equal : b = 120 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock120_checked
  · have equal : b = 121 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock121_checked
  · have equal : b = 122 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock122_checked
  · have equal : b = 123 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock123_checked
  · have equal : b = 124 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock124_checked
  · have equal : b = 125 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock125_checked
  · have equal : b = 126 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock126_checked
  · have equal : b = 127 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock127_checked
  · have equal : b = 128 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock128_checked
  · have equal : b = 129 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock129_checked
  · have equal : b = 130 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock130_checked
  · have equal : b = 131 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock131_checked
  · have equal : b = 132 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock132_checked
  · have equal : b = 133 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock133_checked
  · have equal : b = 134 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock134_checked
  · have equal : b = 135 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock135_checked
  · have equal : b = 136 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock136_checked
  · have equal : b = 137 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock137_checked
  · have equal : b = 138 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock138_checked
  · have equal : b = 139 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock139_checked
  · have equal : b = 140 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock140_checked
  · have equal : b = 141 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock141_checked
  · have equal : b = 142 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock142_checked
  · have equal : b = 143 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock143_checked
  · have equal : b = 144 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock144_checked
  · have equal : b = 145 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock145_checked
  · have equal : b = 146 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock146_checked
  · have equal : b = 147 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock147_checked
  · have equal : b = 148 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock148_checked
  · have equal : b = 149 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock149_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
