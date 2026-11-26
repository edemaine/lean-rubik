module

public import Rubik.OddHTMKernelAPrefixShortCoverPart10
public import Rubik.OddHTMKernelAPrefixShortCoverPart11
public import Rubik.OddHTMKernelAPrefixShortCoverPart12
public import Rubik.OddHTMKernelAPrefixShortCoverPart13
public import Rubik.OddHTMKernelAPrefixShortCoverPart14
public import Rubik.OddHTMKernelAPrefixShortCoverPart15
public import Rubik.OddHTMKernelAPrefixShortCoverPart16
public import Rubik.OddHTMKernelAPrefixShortCoverPart17
public import Rubik.OddHTMKernelAPrefixShortCoverPart18
public import Rubik.OddHTMKernelAPrefixShortCoverPart19
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom30 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 45 then (if b.val < 37 then (if b.val < 33 then (if b.val < 31 then aPrefixShortBlock30 else (if b.val < 32 then aPrefixShortBlock31 else aPrefixShortBlock32)) else (if b.val < 35 then (if b.val < 34 then aPrefixShortBlock33 else aPrefixShortBlock34) else (if b.val < 36 then aPrefixShortBlock35 else aPrefixShortBlock36))) else (if b.val < 41 then (if b.val < 39 then (if b.val < 38 then aPrefixShortBlock37 else aPrefixShortBlock38) else (if b.val < 40 then aPrefixShortBlock39 else aPrefixShortBlock40)) else (if b.val < 43 then (if b.val < 42 then aPrefixShortBlock41 else aPrefixShortBlock42) else (if b.val < 44 then aPrefixShortBlock43 else aPrefixShortBlock44)))) else (if b.val < 52 then (if b.val < 48 then (if b.val < 46 then aPrefixShortBlock45 else (if b.val < 47 then aPrefixShortBlock46 else aPrefixShortBlock47)) else (if b.val < 50 then (if b.val < 49 then aPrefixShortBlock48 else aPrefixShortBlock49) else (if b.val < 51 then aPrefixShortBlock50 else aPrefixShortBlock51))) else (if b.val < 56 then (if b.val < 54 then (if b.val < 53 then aPrefixShortBlock52 else aPrefixShortBlock53) else (if b.val < 55 then aPrefixShortBlock54 else aPrefixShortBlock55)) else (if b.val < 58 then (if b.val < 57 then aPrefixShortBlock56 else aPrefixShortBlock57) else (if b.val < 59 then aPrefixShortBlock58 else aPrefixShortBlock59)))))

theorem aPrefixShortBlocksFrom30_checked (b : Fin 630) (lo : 30 ≤ b.val) (hi : b.val < 60) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom30 b) = true := by
  unfold aPrefixShortBlocksFrom30
  repeat' split
  · have equal : b = 30 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock30_checked
  · have equal : b = 31 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock31_checked
  · have equal : b = 32 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock32_checked
  · have equal : b = 33 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock33_checked
  · have equal : b = 34 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock34_checked
  · have equal : b = 35 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock35_checked
  · have equal : b = 36 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock36_checked
  · have equal : b = 37 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock37_checked
  · have equal : b = 38 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock38_checked
  · have equal : b = 39 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock39_checked
  · have equal : b = 40 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock40_checked
  · have equal : b = 41 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock41_checked
  · have equal : b = 42 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock42_checked
  · have equal : b = 43 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock43_checked
  · have equal : b = 44 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock44_checked
  · have equal : b = 45 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock45_checked
  · have equal : b = 46 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock46_checked
  · have equal : b = 47 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock47_checked
  · have equal : b = 48 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock48_checked
  · have equal : b = 49 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock49_checked
  · have equal : b = 50 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock50_checked
  · have equal : b = 51 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock51_checked
  · have equal : b = 52 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock52_checked
  · have equal : b = 53 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock53_checked
  · have equal : b = 54 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock54_checked
  · have equal : b = 55 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock55_checked
  · have equal : b = 56 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock56_checked
  · have equal : b = 57 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock57_checked
  · have equal : b = 58 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock58_checked
  · have equal : b = 59 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock59_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
