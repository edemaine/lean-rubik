module

public import Rubik.OddHTMSuperflipSound
import Rubik.OddHTMProjectedTripleChecksA
import Rubik.OddHTMProjectedTripleChecksB
import Rubik.OddHTMProjectedTripleChecksC
import Rubik.OddHTMProjectedTripleChecksD
import Rubik.OddHTMSuperflipPrefixChecks0A
import Rubik.OddHTMSuperflipPrefixChecks0B
import Rubik.OddHTMSuperflipPrefixChecks0C
import Rubik.OddHTMSuperflipPrefixChecks1A
import Rubik.OddHTMSuperflipPrefixChecks1B
import Rubik.OddHTMSuperflipPrefixChecks1C
import Mathlib.Tactic

/-! Exclude the superflip edge configuration from words of length at most eleven. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.EdgeEleven

private theorem routes_checked (t : Fin 18) (k : Fin 24) : checkTripleRoute t k = true := by
  fin_cases t
  · exact projectionRoutesA_checked 0 k
  · exact projectionRoutesA_checked 1 k
  · exact projectionRoutesA_checked 2 k
  · exact projectionRoutesA_checked 3 k
  · exact projectionRoutesA_checked 4 k
  · exact projectionRoutesB_checked 0 k
  · exact projectionRoutesB_checked 1 k
  · exact projectionRoutesB_checked 2 k
  · exact projectionRoutesB_checked 3 k
  · exact projectionRoutesB_checked 4 k
  · exact projectionRoutesC_checked 0 k
  · exact projectionRoutesC_checked 1 k
  · exact projectionRoutesC_checked 2 k
  · exact projectionRoutesC_checked 3 k
  · exact projectionRoutesD_checked 0 k
  · exact projectionRoutesD_checked 1 k
  · exact projectionRoutesD_checked 2 k
  · exact projectionRoutesD_checked 3 k

private theorem packets_checked (g : Fin 4) (b : Fin 160) : checkSmallBudget g b = true := by
  fin_cases g
  · exact projectionPacketsA_checked b
  · exact projectionPacketsB_checked b
  · exact projectionPacketsC_checked b
  · exact projectionPacketsD_checked b

private theorem prefixes_checked (h : Fin 2) (t₁ t₂ : Fin 18) :
    checkSecond h t₁ t₂ = true := by
  fin_cases h <;> fin_cases t₁
  · exact superflipPrefix0A_checked 0 t₂
  · exact superflipPrefix0A_checked 1 t₂
  · exact superflipPrefix0A_checked 2 t₂
  · exact superflipPrefix0A_checked 3 t₂
  · exact superflipPrefix0A_checked 4 t₂
  · exact superflipPrefix0A_checked 5 t₂
  · exact superflipPrefix0B_checked 0 t₂
  · exact superflipPrefix0B_checked 1 t₂
  · exact superflipPrefix0B_checked 2 t₂
  · exact superflipPrefix0B_checked 3 t₂
  · exact superflipPrefix0B_checked 4 t₂
  · exact superflipPrefix0B_checked 5 t₂
  · exact superflipPrefix0C_checked 0 t₂
  · exact superflipPrefix0C_checked 1 t₂
  · exact superflipPrefix0C_checked 2 t₂
  · exact superflipPrefix0C_checked 3 t₂
  · exact superflipPrefix0C_checked 4 t₂
  · exact superflipPrefix0C_checked 5 t₂
  · exact superflipPrefix1A_checked 0 t₂
  · exact superflipPrefix1A_checked 1 t₂
  · exact superflipPrefix1A_checked 2 t₂
  · exact superflipPrefix1A_checked 3 t₂
  · exact superflipPrefix1A_checked 4 t₂
  · exact superflipPrefix1A_checked 5 t₂
  · exact superflipPrefix1B_checked 0 t₂
  · exact superflipPrefix1B_checked 1 t₂
  · exact superflipPrefix1B_checked 2 t₂
  · exact superflipPrefix1B_checked 3 t₂
  · exact superflipPrefix1B_checked 4 t₂
  · exact superflipPrefix1B_checked 5 t₂
  · exact superflipPrefix1C_checked 0 t₂
  · exact superflipPrefix1C_checked 1 t₂
  · exact superflipPrefix1C_checked 2 t₂
  · exact superflipPrefix1C_checked 3 t₂
  · exact superflipPrefix1C_checked 4 t₂
  · exact superflipPrefix1C_checked 5 t₂

theorem superflip_not_matched_kernel {w : List Turn} (hlen : w.length ≤ 11)
    (h : MatchesSuperflip w) : False :=
  superflip_no_match_of_replay routes_checked packets_checked prefixes_checked hlen h

end Rubik.Cube.Odd.HTM.EdgeEleven
