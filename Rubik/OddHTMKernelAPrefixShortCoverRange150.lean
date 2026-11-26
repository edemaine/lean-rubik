module

public import Rubik.OddHTMKernelAPrefixShortCoverPart50
public import Rubik.OddHTMKernelAPrefixShortCoverPart51
public import Rubik.OddHTMKernelAPrefixShortCoverPart52
public import Rubik.OddHTMKernelAPrefixShortCoverPart53
public import Rubik.OddHTMKernelAPrefixShortCoverPart54
public import Rubik.OddHTMKernelAPrefixShortCoverPart55
public import Rubik.OddHTMKernelAPrefixShortCoverPart56
public import Rubik.OddHTMKernelAPrefixShortCoverPart57
public import Rubik.OddHTMKernelAPrefixShortCoverPart58
public import Rubik.OddHTMKernelAPrefixShortCoverPart59
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def aPrefixShortBlocksFrom150 (b : Fin 630) : APrefixShortBlock :=
  (if b.val < 165 then (if b.val < 157 then (if b.val < 153 then (if b.val < 151 then aPrefixShortBlock150 else (if b.val < 152 then aPrefixShortBlock151 else aPrefixShortBlock152)) else (if b.val < 155 then (if b.val < 154 then aPrefixShortBlock153 else aPrefixShortBlock154) else (if b.val < 156 then aPrefixShortBlock155 else aPrefixShortBlock156))) else (if b.val < 161 then (if b.val < 159 then (if b.val < 158 then aPrefixShortBlock157 else aPrefixShortBlock158) else (if b.val < 160 then aPrefixShortBlock159 else aPrefixShortBlock160)) else (if b.val < 163 then (if b.val < 162 then aPrefixShortBlock161 else aPrefixShortBlock162) else (if b.val < 164 then aPrefixShortBlock163 else aPrefixShortBlock164)))) else (if b.val < 172 then (if b.val < 168 then (if b.val < 166 then aPrefixShortBlock165 else (if b.val < 167 then aPrefixShortBlock166 else aPrefixShortBlock167)) else (if b.val < 170 then (if b.val < 169 then aPrefixShortBlock168 else aPrefixShortBlock169) else (if b.val < 171 then aPrefixShortBlock170 else aPrefixShortBlock171))) else (if b.val < 176 then (if b.val < 174 then (if b.val < 173 then aPrefixShortBlock172 else aPrefixShortBlock173) else (if b.val < 175 then aPrefixShortBlock174 else aPrefixShortBlock175)) else (if b.val < 178 then (if b.val < 177 then aPrefixShortBlock176 else aPrefixShortBlock177) else (if b.val < 179 then aPrefixShortBlock178 else aPrefixShortBlock179)))))

theorem aPrefixShortBlocksFrom150_checked (b : Fin 630) (lo : 150 ≤ b.val) (hi : b.val < 180) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocksFrom150 b) = true := by
  unfold aPrefixShortBlocksFrom150
  repeat' split
  · have equal : b = 150 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock150_checked
  · have equal : b = 151 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock151_checked
  · have equal : b = 152 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock152_checked
  · have equal : b = 153 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock153_checked
  · have equal : b = 154 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock154_checked
  · have equal : b = 155 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock155_checked
  · have equal : b = 156 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock156_checked
  · have equal : b = 157 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock157_checked
  · have equal : b = 158 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock158_checked
  · have equal : b = 159 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock159_checked
  · have equal : b = 160 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock160_checked
  · have equal : b = 161 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock161_checked
  · have equal : b = 162 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock162_checked
  · have equal : b = 163 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock163_checked
  · have equal : b = 164 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock164_checked
  · have equal : b = 165 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock165_checked
  · have equal : b = 166 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock166_checked
  · have equal : b = 167 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock167_checked
  · have equal : b = 168 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock168_checked
  · have equal : b = 169 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock169_checked
  · have equal : b = 170 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock170_checked
  · have equal : b = 171 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock171_checked
  · have equal : b = 172 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock172_checked
  · have equal : b = 173 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock173_checked
  · have equal : b = 174 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock174_checked
  · have equal : b = 175 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock175_checked
  · have equal : b = 176 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock176_checked
  · have equal : b = 177 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock177_checked
  · have equal : b = 178 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock178_checked
  · have equal : b = 179 := Fin.ext (by omega)
    subst b
    exact aPrefixShortBlock179_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
