module

public import Rubik.OddHTMKernelAPrefixShortCoverPart100
public import Rubik.OddHTMKernelAPrefixShortCoverPart101
public import Rubik.OddHTMKernelAPrefixShortCoverPart102
public import Rubik.OddHTMKernelAPrefixShortCoverPart103
public import Rubik.OddHTMKernelAPrefixShortCoverPart104
public import Rubik.OddHTMKernelAPrefixShortCoverPart105
public import Rubik.OddHTMKernelAPrefixShortCoverPart106
public import Rubik.OddHTMKernelAPrefixShortCoverPart107
public import Rubik.OddHTMKernelAPrefixShortCoverPart108
public import Rubik.OddHTMKernelAPrefixShortCoverPart109
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom300 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 315 then (if b.val < 307 then (if b.val < 303 then (if b.val < 301 then aPrefixShortBlock300 else (if b.val < 302 then aPrefixShortBlock301 else aPrefixShortBlock302)) else (if b.val < 305 then (if b.val < 304 then aPrefixShortBlock303 else aPrefixShortBlock304) else (if b.val < 306 then aPrefixShortBlock305 else aPrefixShortBlock306))) else (if b.val < 311 then (if b.val < 309 then (if b.val < 308 then aPrefixShortBlock307 else aPrefixShortBlock308) else (if b.val < 310 then aPrefixShortBlock309 else aPrefixShortBlock310)) else (if b.val < 313 then (if b.val < 312 then aPrefixShortBlock311 else aPrefixShortBlock312) else (if b.val < 314 then aPrefixShortBlock313 else aPrefixShortBlock314)))) else (if b.val < 322 then (if b.val < 318 then (if b.val < 316 then aPrefixShortBlock315 else (if b.val < 317 then aPrefixShortBlock316 else aPrefixShortBlock317)) else (if b.val < 320 then (if b.val < 319 then aPrefixShortBlock318 else aPrefixShortBlock319) else (if b.val < 321 then aPrefixShortBlock320 else aPrefixShortBlock321))) else (if b.val < 326 then (if b.val < 324 then (if b.val < 323 then aPrefixShortBlock322 else aPrefixShortBlock323) else (if b.val < 325 then aPrefixShortBlock324 else aPrefixShortBlock325)) else (if b.val < 328 then (if b.val < 327 then aPrefixShortBlock326 else aPrefixShortBlock327) else (if b.val < 329 then aPrefixShortBlock328 else aPrefixShortBlock329)))))

theorem aPrefixShortBlocksFrom300_checked (b : Fin 630) (lo : 300 ≤ b.val) (hi : b.val < 330) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom300 b) = true := by
  unfold aPrefixShortBlocksFrom300
  repeat' split
  · have equal : b = 300 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock300_checked
  · have equal : b = 301 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock301_checked
  · have equal : b = 302 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock302_checked
  · have equal : b = 303 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock303_checked
  · have equal : b = 304 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock304_checked
  · have equal : b = 305 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock305_checked
  · have equal : b = 306 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock306_checked
  · have equal : b = 307 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock307_checked
  · have equal : b = 308 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock308_checked
  · have equal : b = 309 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock309_checked
  · have equal : b = 310 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock310_checked
  · have equal : b = 311 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock311_checked
  · have equal : b = 312 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock312_checked
  · have equal : b = 313 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock313_checked
  · have equal : b = 314 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock314_checked
  · have equal : b = 315 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock315_checked
  · have equal : b = 316 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock316_checked
  · have equal : b = 317 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock317_checked
  · have equal : b = 318 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock318_checked
  · have equal : b = 319 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock319_checked
  · have equal : b = 320 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock320_checked
  · have equal : b = 321 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock321_checked
  · have equal : b = 322 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock322_checked
  · have equal : b = 323 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock323_checked
  · have equal : b = 324 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock324_checked
  · have equal : b = 325 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock325_checked
  · have equal : b = 326 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock326_checked
  · have equal : b = 327 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock327_checked
  · have equal : b = 328 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock328_checked
  · have equal : b = 329 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock329_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
