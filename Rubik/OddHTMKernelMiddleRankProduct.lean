module

public import Rubik.OddHTMKernelCosetRawLanePoint
import Mathlib.Tactic

/-! Replay multiplication of the twenty-four middle-edge permutations. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def rankedMiddlePermutation : Equiv.Perm (Fin 4) ≃ Fin 24 :=
  (permIndex 4).trans (finCongr (by decide))

def middleRankProducts : Vector Nat 24 := #v[
  0xbdab49ca307b9ac5a928398a418820,
  0x73e1163695b5e534254b31c4321401,
  0xb5e72ad14b39928845ac7b88508062,
  0x31d6a42653bda956363073c0129043,
  0x399095a9ac73e309ca95bd82010ca4,
  0x7b98d8452831d4bad253b5c6200485,
  0x9ca95bda116b1ee290620816a4a0e6,
  0x6363073eb494ed710c850050952cc7,
  0x94ef6a5485080628c1ee6b14b39928,
  0x4a410ed79cab473e11634c75a909,
  0x8043291ee63611bdab49c8e64256a,
  0x6b1cf8c06200485a56d794d2831d4b,
  0xa56d794ca41882052ce64a2307b9ac,
  0x10c85006f6ad27231d6a425cf8458d,
  0xad253b5d6a4a0e62142018a116b1ee,
  0x4254b31e72a56f6004a410d8d8c1cf,
  0x4a0c752c2010ca494ef6a55ac73e30,
  0x18801214e64256ab5e72ad1ee63611,
  0x29062081cf8458d399095aaf6ad272,
  0x8c1ee6b043214014a0c752e95b5e53,
  0x21420188c75a9097b98d846d79cab4,
  0x52ce64a001290436b1cf8c253bda95,
  0x5a9283998d8c1cf0804329272a56f6,
  0x845ac7b90952cc718801216b494ed7
]

def recordedMiddleProduct (a b : Fin 24) : Fin 24 :=
  Fin.ofNat 24 ((middleRankProducts[a.val] >>> (5 * b.val)) &&& 31)

private theorem middleRankProducts_checked (a : Fin 24) :
    (List.finRange 24).all (fun b => recordedMiddleProduct a b ==
      rankedMiddlePermutation (rankedMiddlePermutation.symm a * rankedMiddlePermutation.symm b)) = true := by
  fin_cases a <;> decide +kernel

theorem recordedMiddleProduct_eq (a b : Fin 24) :
    recordedMiddleProduct a b = rankedMiddlePermutation (rankedMiddlePermutation.symm a * rankedMiddlePermutation.symm b) :=
  beq_iff_eq.mp (List.all_eq_true.mp (middleRankProducts_checked a) b (List.mem_finRange b))

theorem recordedMiddleProduct_step (a : preservedPhase) (b : Fin 24) :
    recordedMiddleProduct (rankedMiddlePermutation (middle a)) b = (step a (0, 0, b)).2.2 := by
  rw [recordedMiddleProduct_eq, Equiv.symm_apply_apply]
  rfl


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
