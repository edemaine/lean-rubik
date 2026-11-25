module

public import Rubik.OddHTMKernelFiveTurnRosterData
public import Rubik.OddHTMKernelFourTurnRosterWords
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart0
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart1
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart2
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart3
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart4
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart5
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart6
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart7
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart8
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart9
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart10
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart11
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart12
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart13
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart14
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart15
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart16
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart17
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart18
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart19
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart20
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart21
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart22
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart23
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart24
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart25
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart26
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart27
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart28
public import Rubik.OddHTMKernelFiveTurnRosterWordsPart29
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs shallowRosterKeys

def fiveTurnNewWords : List (Nat × List (Fin 18)) :=
  fiveTurnNewWords0 ++
  fiveTurnNewWords1 ++
  fiveTurnNewWords2 ++
  fiveTurnNewWords3 ++
  fiveTurnNewWords4 ++
  fiveTurnNewWords5 ++
  fiveTurnNewWords6 ++
  fiveTurnNewWords7 ++
  fiveTurnNewWords8 ++
  fiveTurnNewWords9 ++
  fiveTurnNewWords10 ++
  fiveTurnNewWords11 ++
  fiveTurnNewWords12 ++
  fiveTurnNewWords13 ++
  fiveTurnNewWords14 ++
  fiveTurnNewWords15 ++
  fiveTurnNewWords16 ++
  fiveTurnNewWords17 ++
  fiveTurnNewWords18 ++
  fiveTurnNewWords19 ++
  fiveTurnNewWords20 ++
  fiveTurnNewWords21 ++
  fiveTurnNewWords22 ++
  fiveTurnNewWords23 ++
  fiveTurnNewWords24 ++
  fiveTurnNewWords25 ++
  fiveTurnNewWords26 ++
  fiveTurnNewWords27 ++
  fiveTurnNewWords28 ++
  fiveTurnNewWords29

private theorem fiveTurnNewWords_ranks : fiveTurnNewWords.map Prod.fst = freshFiveTurnRanks := by
  decide +kernel

private theorem fiveTurnNewWords_checked : fiveTurnNewWords.all checkFiveTurnWord = true := by
  simp only [fiveTurnNewWords, List.all_append, Bool.and_self,
    fiveTurnNewWords0_checked,
    fiveTurnNewWords1_checked,
    fiveTurnNewWords2_checked,
    fiveTurnNewWords3_checked,
    fiveTurnNewWords4_checked,
    fiveTurnNewWords5_checked,
    fiveTurnNewWords6_checked,
    fiveTurnNewWords7_checked,
    fiveTurnNewWords8_checked,
    fiveTurnNewWords9_checked,
    fiveTurnNewWords10_checked,
    fiveTurnNewWords11_checked,
    fiveTurnNewWords12_checked,
    fiveTurnNewWords13_checked,
    fiveTurnNewWords14_checked,
    fiveTurnNewWords15_checked,
    fiveTurnNewWords16_checked,
    fiveTurnNewWords17_checked,
    fiveTurnNewWords18_checked,
    fiveTurnNewWords19_checked,
    fiveTurnNewWords20_checked,
    fiveTurnNewWords21_checked,
    fiveTurnNewWords22_checked,
    fiveTurnNewWords23_checked,
    fiveTurnNewWords24_checked,
    fiveTurnNewWords25_checked,
    fiveTurnNewWords26_checked,
    fiveTurnNewWords27_checked,
    fiveTurnNewWords28_checked,
    fiveTurnNewWords29_checked]

theorem fiveTurnRosterRanks_word {rank : Nat} (member : rank ∈ fiveTurnRosterRanks) :
    ∃ w : List Turn, w.length ≤ 5 ∧ IsCanonical (jobKey w) ∧ (validWordKey w).rank.val = rank := by
  rcases List.mem_append.mp member with old | fresh
  · obtain ⟨w, canonical, address, inRoster⟩ := shallowRosterRanks_sound rank old
    obtain ⟨v, length, key⟩ := shallowRosterKeys_word (k := validWordKey w) inRoster
    have jobs : jobKey v = jobKey w := by
      simpa only [validWordKey_unpack] using congrArg ValidJobKey.unpack key
    exact ⟨v, length.trans (by decide), jobs.symm ▸ canonical, key.symm ▸ address⟩
  · rw [← fiveTurnNewWords_ranks] at fresh
    obtain ⟨⟨r, digits⟩, used, eq⟩ := List.mem_map.mp fresh
    have cert := List.all_eq_true.mp fiveTurnNewWords_checked (r,digits) used
    obtain ⟨v, length, canonical, address⟩ := checkFiveTurnWord_sound cert
    exact ⟨v, le_of_eq length, canonical, address.trans eq⟩

end Rubik.Cube.Odd.HTM.KernelCover
