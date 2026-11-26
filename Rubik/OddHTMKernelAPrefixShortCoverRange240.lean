module

public import Rubik.OddHTMKernelAPrefixShortCoverPart80
public import Rubik.OddHTMKernelAPrefixShortCoverPart81
public import Rubik.OddHTMKernelAPrefixShortCoverPart82
public import Rubik.OddHTMKernelAPrefixShortCoverPart83
public import Rubik.OddHTMKernelAPrefixShortCoverPart84
public import Rubik.OddHTMKernelAPrefixShortCoverPart85
public import Rubik.OddHTMKernelAPrefixShortCoverPart86
public import Rubik.OddHTMKernelAPrefixShortCoverPart87
public import Rubik.OddHTMKernelAPrefixShortCoverPart88
public import Rubik.OddHTMKernelAPrefixShortCoverPart89
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom240 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 255 then (if b.val < 247 then (if b.val < 243 then (if b.val < 241 then aPrefixShortBlock240 else (if b.val < 242 then aPrefixShortBlock241 else aPrefixShortBlock242)) else (if b.val < 245 then (if b.val < 244 then aPrefixShortBlock243 else aPrefixShortBlock244) else (if b.val < 246 then aPrefixShortBlock245 else aPrefixShortBlock246))) else (if b.val < 251 then (if b.val < 249 then (if b.val < 248 then aPrefixShortBlock247 else aPrefixShortBlock248) else (if b.val < 250 then aPrefixShortBlock249 else aPrefixShortBlock250)) else (if b.val < 253 then (if b.val < 252 then aPrefixShortBlock251 else aPrefixShortBlock252) else (if b.val < 254 then aPrefixShortBlock253 else aPrefixShortBlock254)))) else (if b.val < 262 then (if b.val < 258 then (if b.val < 256 then aPrefixShortBlock255 else (if b.val < 257 then aPrefixShortBlock256 else aPrefixShortBlock257)) else (if b.val < 260 then (if b.val < 259 then aPrefixShortBlock258 else aPrefixShortBlock259) else (if b.val < 261 then aPrefixShortBlock260 else aPrefixShortBlock261))) else (if b.val < 266 then (if b.val < 264 then (if b.val < 263 then aPrefixShortBlock262 else aPrefixShortBlock263) else (if b.val < 265 then aPrefixShortBlock264 else aPrefixShortBlock265)) else (if b.val < 268 then (if b.val < 267 then aPrefixShortBlock266 else aPrefixShortBlock267) else (if b.val < 269 then aPrefixShortBlock268 else aPrefixShortBlock269)))))

theorem aPrefixShortBlocksFrom240_checked (b : Fin 630) (lo : 240 ≤ b.val) (hi : b.val < 270) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom240 b) = true := by
  unfold aPrefixShortBlocksFrom240
  repeat' split
  · have equal : b = 240 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock240_checked
  · have equal : b = 241 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock241_checked
  · have equal : b = 242 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock242_checked
  · have equal : b = 243 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock243_checked
  · have equal : b = 244 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock244_checked
  · have equal : b = 245 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock245_checked
  · have equal : b = 246 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock246_checked
  · have equal : b = 247 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock247_checked
  · have equal : b = 248 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock248_checked
  · have equal : b = 249 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock249_checked
  · have equal : b = 250 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock250_checked
  · have equal : b = 251 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock251_checked
  · have equal : b = 252 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock252_checked
  · have equal : b = 253 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock253_checked
  · have equal : b = 254 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock254_checked
  · have equal : b = 255 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock255_checked
  · have equal : b = 256 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock256_checked
  · have equal : b = 257 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock257_checked
  · have equal : b = 258 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock258_checked
  · have equal : b = 259 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock259_checked
  · have equal : b = 260 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock260_checked
  · have equal : b = 261 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock261_checked
  · have equal : b = 262 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock262_checked
  · have equal : b = 263 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock263_checked
  · have equal : b = 264 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock264_checked
  · have equal : b = 265 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock265_checked
  · have equal : b = 266 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock266_checked
  · have equal : b = 267 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock267_checked
  · have equal : b = 268 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock268_checked
  · have equal : b = 269 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock269_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
