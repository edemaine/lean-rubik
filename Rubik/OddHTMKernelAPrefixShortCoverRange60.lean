module

public import Rubik.OddHTMKernelAPrefixShortCoverPart20
public import Rubik.OddHTMKernelAPrefixShortCoverPart21
public import Rubik.OddHTMKernelAPrefixShortCoverPart22
public import Rubik.OddHTMKernelAPrefixShortCoverPart23
public import Rubik.OddHTMKernelAPrefixShortCoverPart24
public import Rubik.OddHTMKernelAPrefixShortCoverPart25
public import Rubik.OddHTMKernelAPrefixShortCoverPart26
public import Rubik.OddHTMKernelAPrefixShortCoverPart27
public import Rubik.OddHTMKernelAPrefixShortCoverPart28
public import Rubik.OddHTMKernelAPrefixShortCoverPart29
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom60 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 75 then (if b.val < 67 then (if b.val < 63 then (if b.val < 61 then aPrefixShortBlock60 else (if b.val < 62 then aPrefixShortBlock61 else aPrefixShortBlock62)) else (if b.val < 65 then (if b.val < 64 then aPrefixShortBlock63 else aPrefixShortBlock64) else (if b.val < 66 then aPrefixShortBlock65 else aPrefixShortBlock66))) else (if b.val < 71 then (if b.val < 69 then (if b.val < 68 then aPrefixShortBlock67 else aPrefixShortBlock68) else (if b.val < 70 then aPrefixShortBlock69 else aPrefixShortBlock70)) else (if b.val < 73 then (if b.val < 72 then aPrefixShortBlock71 else aPrefixShortBlock72) else (if b.val < 74 then aPrefixShortBlock73 else aPrefixShortBlock74)))) else (if b.val < 82 then (if b.val < 78 then (if b.val < 76 then aPrefixShortBlock75 else (if b.val < 77 then aPrefixShortBlock76 else aPrefixShortBlock77)) else (if b.val < 80 then (if b.val < 79 then aPrefixShortBlock78 else aPrefixShortBlock79) else (if b.val < 81 then aPrefixShortBlock80 else aPrefixShortBlock81))) else (if b.val < 86 then (if b.val < 84 then (if b.val < 83 then aPrefixShortBlock82 else aPrefixShortBlock83) else (if b.val < 85 then aPrefixShortBlock84 else aPrefixShortBlock85)) else (if b.val < 88 then (if b.val < 87 then aPrefixShortBlock86 else aPrefixShortBlock87) else (if b.val < 89 then aPrefixShortBlock88 else aPrefixShortBlock89)))))

theorem aPrefixShortBlocksFrom60_checked (b : Fin 630) (lo : 60 ≤ b.val) (hi : b.val < 90) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom60 b) = true := by
  unfold aPrefixShortBlocksFrom60
  repeat' split
  · have equal : b = 60 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock60_checked
  · have equal : b = 61 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock61_checked
  · have equal : b = 62 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock62_checked
  · have equal : b = 63 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock63_checked
  · have equal : b = 64 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock64_checked
  · have equal : b = 65 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock65_checked
  · have equal : b = 66 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock66_checked
  · have equal : b = 67 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock67_checked
  · have equal : b = 68 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock68_checked
  · have equal : b = 69 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock69_checked
  · have equal : b = 70 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock70_checked
  · have equal : b = 71 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock71_checked
  · have equal : b = 72 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock72_checked
  · have equal : b = 73 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock73_checked
  · have equal : b = 74 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock74_checked
  · have equal : b = 75 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock75_checked
  · have equal : b = 76 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock76_checked
  · have equal : b = 77 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock77_checked
  · have equal : b = 78 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock78_checked
  · have equal : b = 79 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock79_checked
  · have equal : b = 80 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock80_checked
  · have equal : b = 81 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock81_checked
  · have equal : b = 82 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock82_checked
  · have equal : b = 83 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock83_checked
  · have equal : b = 84 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock84_checked
  · have equal : b = 85 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock85_checked
  · have equal : b = 86 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock86_checked
  · have equal : b = 87 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock87_checked
  · have equal : b = 88 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock88_checked
  · have equal : b = 89 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock89_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
