module

public import Rubik.OddHTMKernelAPrefixShortCoverPart90
public import Rubik.OddHTMKernelAPrefixShortCoverPart91
public import Rubik.OddHTMKernelAPrefixShortCoverPart92
public import Rubik.OddHTMKernelAPrefixShortCoverPart93
public import Rubik.OddHTMKernelAPrefixShortCoverPart94
public import Rubik.OddHTMKernelAPrefixShortCoverPart95
public import Rubik.OddHTMKernelAPrefixShortCoverPart96
public import Rubik.OddHTMKernelAPrefixShortCoverPart97
public import Rubik.OddHTMKernelAPrefixShortCoverPart98
public import Rubik.OddHTMKernelAPrefixShortCoverPart99
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom270 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 285 then (if b.val < 277 then (if b.val < 273 then (if b.val < 271 then aPrefixShortBlock270 else (if b.val < 272 then aPrefixShortBlock271 else aPrefixShortBlock272)) else (if b.val < 275 then (if b.val < 274 then aPrefixShortBlock273 else aPrefixShortBlock274) else (if b.val < 276 then aPrefixShortBlock275 else aPrefixShortBlock276))) else (if b.val < 281 then (if b.val < 279 then (if b.val < 278 then aPrefixShortBlock277 else aPrefixShortBlock278) else (if b.val < 280 then aPrefixShortBlock279 else aPrefixShortBlock280)) else (if b.val < 283 then (if b.val < 282 then aPrefixShortBlock281 else aPrefixShortBlock282) else (if b.val < 284 then aPrefixShortBlock283 else aPrefixShortBlock284)))) else (if b.val < 292 then (if b.val < 288 then (if b.val < 286 then aPrefixShortBlock285 else (if b.val < 287 then aPrefixShortBlock286 else aPrefixShortBlock287)) else (if b.val < 290 then (if b.val < 289 then aPrefixShortBlock288 else aPrefixShortBlock289) else (if b.val < 291 then aPrefixShortBlock290 else aPrefixShortBlock291))) else (if b.val < 296 then (if b.val < 294 then (if b.val < 293 then aPrefixShortBlock292 else aPrefixShortBlock293) else (if b.val < 295 then aPrefixShortBlock294 else aPrefixShortBlock295)) else (if b.val < 298 then (if b.val < 297 then aPrefixShortBlock296 else aPrefixShortBlock297) else (if b.val < 299 then aPrefixShortBlock298 else aPrefixShortBlock299)))))

theorem aPrefixShortBlocksFrom270_checked (b : Fin 630) (lo : 270 ≤ b.val) (hi : b.val < 300) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom270 b) = true := by
  unfold aPrefixShortBlocksFrom270
  repeat' split
  · have equal : b = 270 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock270_checked
  · have equal : b = 271 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock271_checked
  · have equal : b = 272 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock272_checked
  · have equal : b = 273 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock273_checked
  · have equal : b = 274 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock274_checked
  · have equal : b = 275 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock275_checked
  · have equal : b = 276 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock276_checked
  · have equal : b = 277 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock277_checked
  · have equal : b = 278 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock278_checked
  · have equal : b = 279 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock279_checked
  · have equal : b = 280 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock280_checked
  · have equal : b = 281 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock281_checked
  · have equal : b = 282 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock282_checked
  · have equal : b = 283 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock283_checked
  · have equal : b = 284 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock284_checked
  · have equal : b = 285 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock285_checked
  · have equal : b = 286 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock286_checked
  · have equal : b = 287 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock287_checked
  · have equal : b = 288 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock288_checked
  · have equal : b = 289 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock289_checked
  · have equal : b = 290 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock290_checked
  · have equal : b = 291 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock291_checked
  · have equal : b = 292 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock292_checked
  · have equal : b = 293 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock293_checked
  · have equal : b = 294 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock294_checked
  · have equal : b = 295 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock295_checked
  · have equal : b = 296 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock296_checked
  · have equal : b = 297 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock297_checked
  · have equal : b = 298 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock298_checked
  · have equal : b = 299 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock299_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
