module

public import Rubik.OddHTMKernelAPrefixShortCoverPart60
public import Rubik.OddHTMKernelAPrefixShortCoverPart61
public import Rubik.OddHTMKernelAPrefixShortCoverPart62
public import Rubik.OddHTMKernelAPrefixShortCoverPart63
public import Rubik.OddHTMKernelAPrefixShortCoverPart64
public import Rubik.OddHTMKernelAPrefixShortCoverPart65
public import Rubik.OddHTMKernelAPrefixShortCoverPart66
public import Rubik.OddHTMKernelAPrefixShortCoverPart67
public import Rubik.OddHTMKernelAPrefixShortCoverPart68
public import Rubik.OddHTMKernelAPrefixShortCoverPart69
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom180 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 195 then (if b.val < 187 then (if b.val < 183 then (if b.val < 181 then aPrefixShortBlock180 else (if b.val < 182 then aPrefixShortBlock181 else aPrefixShortBlock182)) else (if b.val < 185 then (if b.val < 184 then aPrefixShortBlock183 else aPrefixShortBlock184) else (if b.val < 186 then aPrefixShortBlock185 else aPrefixShortBlock186))) else (if b.val < 191 then (if b.val < 189 then (if b.val < 188 then aPrefixShortBlock187 else aPrefixShortBlock188) else (if b.val < 190 then aPrefixShortBlock189 else aPrefixShortBlock190)) else (if b.val < 193 then (if b.val < 192 then aPrefixShortBlock191 else aPrefixShortBlock192) else (if b.val < 194 then aPrefixShortBlock193 else aPrefixShortBlock194)))) else (if b.val < 202 then (if b.val < 198 then (if b.val < 196 then aPrefixShortBlock195 else (if b.val < 197 then aPrefixShortBlock196 else aPrefixShortBlock197)) else (if b.val < 200 then (if b.val < 199 then aPrefixShortBlock198 else aPrefixShortBlock199) else (if b.val < 201 then aPrefixShortBlock200 else aPrefixShortBlock201))) else (if b.val < 206 then (if b.val < 204 then (if b.val < 203 then aPrefixShortBlock202 else aPrefixShortBlock203) else (if b.val < 205 then aPrefixShortBlock204 else aPrefixShortBlock205)) else (if b.val < 208 then (if b.val < 207 then aPrefixShortBlock206 else aPrefixShortBlock207) else (if b.val < 209 then aPrefixShortBlock208 else aPrefixShortBlock209)))))

theorem aPrefixShortBlocksFrom180_checked (b : Fin 630) (lo : 180 ≤ b.val) (hi : b.val < 210) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom180 b) = true := by
  unfold aPrefixShortBlocksFrom180
  repeat' split
  · have equal : b = 180 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock180_checked
  · have equal : b = 181 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock181_checked
  · have equal : b = 182 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock182_checked
  · have equal : b = 183 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock183_checked
  · have equal : b = 184 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock184_checked
  · have equal : b = 185 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock185_checked
  · have equal : b = 186 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock186_checked
  · have equal : b = 187 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock187_checked
  · have equal : b = 188 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock188_checked
  · have equal : b = 189 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock189_checked
  · have equal : b = 190 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock190_checked
  · have equal : b = 191 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock191_checked
  · have equal : b = 192 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock192_checked
  · have equal : b = 193 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock193_checked
  · have equal : b = 194 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock194_checked
  · have equal : b = 195 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock195_checked
  · have equal : b = 196 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock196_checked
  · have equal : b = 197 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock197_checked
  · have equal : b = 198 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock198_checked
  · have equal : b = 199 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock199_checked
  · have equal : b = 200 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock200_checked
  · have equal : b = 201 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock201_checked
  · have equal : b = 202 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock202_checked
  · have equal : b = 203 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock203_checked
  · have equal : b = 204 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock204_checked
  · have equal : b = 205 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock205_checked
  · have equal : b = 206 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock206_checked
  · have equal : b = 207 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock207_checked
  · have equal : b = 208 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock208_checked
  · have equal : b = 209 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock209_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
