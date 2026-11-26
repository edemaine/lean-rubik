module

public import Rubik.OddHTMKernelAPrefixShortCoverPart70
public import Rubik.OddHTMKernelAPrefixShortCoverPart71
public import Rubik.OddHTMKernelAPrefixShortCoverPart72
public import Rubik.OddHTMKernelAPrefixShortCoverPart73
public import Rubik.OddHTMKernelAPrefixShortCoverPart74
public import Rubik.OddHTMKernelAPrefixShortCoverPart75
public import Rubik.OddHTMKernelAPrefixShortCoverPart76
public import Rubik.OddHTMKernelAPrefixShortCoverPart77
public import Rubik.OddHTMKernelAPrefixShortCoverPart78
public import Rubik.OddHTMKernelAPrefixShortCoverPart79
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom210 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 225 then (if b.val < 217 then (if b.val < 213 then (if b.val < 211 then aPrefixShortBlock210 else (if b.val < 212 then aPrefixShortBlock211 else aPrefixShortBlock212)) else (if b.val < 215 then (if b.val < 214 then aPrefixShortBlock213 else aPrefixShortBlock214) else (if b.val < 216 then aPrefixShortBlock215 else aPrefixShortBlock216))) else (if b.val < 221 then (if b.val < 219 then (if b.val < 218 then aPrefixShortBlock217 else aPrefixShortBlock218) else (if b.val < 220 then aPrefixShortBlock219 else aPrefixShortBlock220)) else (if b.val < 223 then (if b.val < 222 then aPrefixShortBlock221 else aPrefixShortBlock222) else (if b.val < 224 then aPrefixShortBlock223 else aPrefixShortBlock224)))) else (if b.val < 232 then (if b.val < 228 then (if b.val < 226 then aPrefixShortBlock225 else (if b.val < 227 then aPrefixShortBlock226 else aPrefixShortBlock227)) else (if b.val < 230 then (if b.val < 229 then aPrefixShortBlock228 else aPrefixShortBlock229) else (if b.val < 231 then aPrefixShortBlock230 else aPrefixShortBlock231))) else (if b.val < 236 then (if b.val < 234 then (if b.val < 233 then aPrefixShortBlock232 else aPrefixShortBlock233) else (if b.val < 235 then aPrefixShortBlock234 else aPrefixShortBlock235)) else (if b.val < 238 then (if b.val < 237 then aPrefixShortBlock236 else aPrefixShortBlock237) else (if b.val < 239 then aPrefixShortBlock238 else aPrefixShortBlock239)))))

theorem aPrefixShortBlocksFrom210_checked (b : Fin 630) (lo : 210 ≤ b.val) (hi : b.val < 240) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom210 b) = true := by
  unfold aPrefixShortBlocksFrom210
  repeat' split
  · have equal : b = 210 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock210_checked
  · have equal : b = 211 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock211_checked
  · have equal : b = 212 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock212_checked
  · have equal : b = 213 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock213_checked
  · have equal : b = 214 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock214_checked
  · have equal : b = 215 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock215_checked
  · have equal : b = 216 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock216_checked
  · have equal : b = 217 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock217_checked
  · have equal : b = 218 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock218_checked
  · have equal : b = 219 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock219_checked
  · have equal : b = 220 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock220_checked
  · have equal : b = 221 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock221_checked
  · have equal : b = 222 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock222_checked
  · have equal : b = 223 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock223_checked
  · have equal : b = 224 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock224_checked
  · have equal : b = 225 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock225_checked
  · have equal : b = 226 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock226_checked
  · have equal : b = 227 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock227_checked
  · have equal : b = 228 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock228_checked
  · have equal : b = 229 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock229_checked
  · have equal : b = 230 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock230_checked
  · have equal : b = 231 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock231_checked
  · have equal : b = 232 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock232_checked
  · have equal : b = 233 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock233_checked
  · have equal : b = 234 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock234_checked
  · have equal : b = 235 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock235_checked
  · have equal : b = 236 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock236_checked
  · have equal : b = 237 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock237_checked
  · have equal : b = 238 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock238_checked
  · have equal : b = 239 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock239_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
