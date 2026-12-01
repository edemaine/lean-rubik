module

public import Rubik.Slotnet61GreedyMasks
import Mathlib.Tactic
meta import Lean
meta import Rubik.Slotnet61GreedyMasks
meta import Rubik.Slotnet61Routing
meta import Rubik.NetworkBitmap

/-! Evaluate closed bitmap expressions into checkpoint values for replay.
The equalities checking the checkpoints are ordinary kernel proofs.
The literal checkpoint values are proof data, so they need no executable code. -/

public meta section

open Lean Elab Term Meta

syntax (name := bitmapCheckpoint) "bitmap_checkpoint% " term : term
syntax (name := bitmapCheckpoints) "bitmap_checkpoints% " term : term

@[term_elab bitmapCheckpoint] unsafe def elabBitmapCheckpoint : TermElab := fun stx _ => withoutExporting do
  let `(bitmap_checkpoint% $term) := stx | throwUnsupportedSyntax
  let e ← elabTermEnsuringType term (mkConst ``Nat)
  let value ← evalExpr Nat (mkConst ``Nat) (← instantiateMVars e)
  return mkNatLit value

@[term_elab bitmapCheckpoints] unsafe def elabBitmapCheckpoints : TermElab := fun stx _ => withoutExporting do
  let `(bitmap_checkpoints% $term) := stx | throwUnsupportedSyntax
  let type := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  let e ← elabTermEnsuringType term type
  let values ← evalExpr (List Nat) type (← instantiateMVars e)
  mkListLit (mkConst ``Nat) (values.map mkNatLit)

end

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Network TwoOptionNetwork

def reachSnapshotInputs : List Nat :=
  (List.range 25).map fun i => binaryReachable (split24.drop i) 255#24

private noncomputable def snapshotTable : List Nat := bitmap_checkpoints% reachSnapshotInputs

private noncomputable def snapshot (i : ℕ) : Nat := snapshotTable[i]?.getD 0

private def backStep (stage : SwapOptions 24) (data : ℕ) : ℕ :=
  stagePreimageBitmap (stage false) data ||| stagePreimageBitmap (stage true) data

private theorem backStep_spec (s : SwapOptions 24) (ts : List (SwapOptions 24))
    (data : ℕ) (h : binaryReachable ts 255#24 = data) :
    binaryReachable (s :: ts) 255#24 = backStep s data := by
  simp only [binaryReachable, backStep, h]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem snapshot_step (i : Fin 24) : backStep split24[i.val]! (snapshot (i.val + 1)) = snapshot i.val := by
  fin_cases i <;> rfl

private theorem drop_link (i : Fin 24) : split24.drop i.val = split24[i.val]! :: split24.drop (i.val + 1) := by
  fin_cases i <;> rfl

private theorem snapshot_sound (i : ℕ) (hi : i ≤ 24) : binaryReachable (split24.drop i) 255#24 = snapshot i := by
  refine Nat.decreasingInduction' (n := 24) (motive := fun j =>
    binaryReachable (split24.drop j) 255#24 = snapshot j) ?_ hi ?_
  · intro k hk _ ih
    let j : Fin 24 := ⟨k, hk⟩
    calc
      _ = binaryReachable (split24[j.val]! :: split24.drop (j.val + 1)) 255#24 :=
        congrArg (fun xs => binaryReachable xs 255#24) (drop_link j)
      _ = backStep split24[j.val]! (snapshot (j.val + 1)) := backStep_spec _ _ _ ih
      _ = _ := snapshot_step j
  · rfl

private noncomputable def cachedPrefix (a b : Bool) : Nat :=
  stagePreimageBitmap (split24[0]! a) (stagePreimageBitmap (split24[1]! b) (snapshot 2))

private theorem cachedPrefix_spec (a b : Bool) : split24Prefix a b = cachedPrefix a b := by
  simp only [split24Prefix, cachedPrefix, snapshot_sound 2 (by decide)]

private noncomputable def prefix00 : Nat := bitmap_checkpoint% split24Prefix false false
private noncomputable def prefix10 : Nat := bitmap_checkpoint% split24Prefix true false
private noncomputable def prefix01 : Nat := bitmap_checkpoint% split24Prefix false true
private noncomputable def prefix11 : Nat := bitmap_checkpoint% split24Prefix true true

private theorem prefix00_spec : split24Prefix false false = prefix00 :=
  (cachedPrefix_spec _ _).trans rfl
private theorem prefix10_spec : split24Prefix true false = prefix10 :=
  (cachedPrefix_spec _ _).trans rfl
private theorem prefix01_spec : split24Prefix false true = prefix01 :=
  (cachedPrefix_spec _ _).trans rfl
private theorem prefix11_spec : split24Prefix true true = prefix11 :=
  (cachedPrefix_spec _ _).trans rfl


private noncomputable def firstOn : ℕ := bitmap_checkpoint% split24FirstOn

private noncomputable def secondOn : ℕ := bitmap_checkpoint% split24SecondOn

private theorem firstOn_spec : split24FirstOn = firstOn := by
  rw [split24FirstOn, prefix00_spec, prefix10_spec, prefix01_spec, prefix11_spec]
  rfl

private theorem secondOn_spec : split24SecondOn = secondOn := by
  rw [split24SecondOn, prefix00_spec, prefix10_spec, prefix01_spec, prefix11_spec]
  rfl

private noncomputable def preimage (data : ℕ) : ℕ :=
  controlledPrefixPreimage (snapshot 0) firstOn secondOn split24[0]! split24[1]! data

private theorem preimage_spec (data : ℕ) : prefix24Preimage data = preimage data := by
  have h : weightBitmap 24 8 = snapshot 0 := split24Checked.symm.trans (snapshot_sound 0 (by decide))
  rw [prefix24Preimage, preimage, h, firstOn_spec, secondOn_spec]

private def force (s : SwapOptions 24) (tail : ℕ) : ℕ :=
  subtractBitmap (stagePreimageBitmap (s true) tail) (stagePreimageBitmap (s false) tail)

private theorem force_spec (s : SwapOptions 24) (ts : List (SwapOptions 24))
    (tail : ℕ) (h : binaryReachable ts 255#24 = tail) :
    forcedMask s ts 255#24 = force s tail := by
  simp only [forcedMask, defaultMask, force, h]

private def pull (s : SwapOptions 24) (tail data : ℕ) : ℕ :=
  let off := stagePreimageBitmap (s false) tail
  (stagePreimageBitmap (s false) data &&& off) ||| subtractBitmap (stagePreimageBitmap (s true) data) off

private theorem pull_spec (s : SwapOptions 24) (ts : List (SwapOptions 24))
    (tail data : ℕ) (h : binaryReachable ts 255#24 = tail) :
    greedyPreimage s ts 255#24 data = pull s tail data := by
  simp only [greedyPreimage, defaultMask, pull, h]

private noncomputable def force2 : ℕ := bitmap_checkpoint% forcedMask split24[2]! (split24.drop 3) 255#24

private theorem force2_spec : forcedMask split24[2]! (split24.drop 3) 255#24 = force2 :=
  (force_spec _ _ _ (snapshot_sound 3 (by decide))).trans rfl

noncomputable def cachedThirdOn : ℕ := bitmap_checkpoint% split24ThirdOn

theorem cachedThirdOn_spec : split24ThirdOn = cachedThirdOn := by
  rw [split24ThirdOn, preimage_spec, force2_spec]
  rfl

private noncomputable def force3 : ℕ := bitmap_checkpoint% forcedMask split24[3]! (split24.drop 4) 255#24

private theorem force3_spec : forcedMask split24[3]! (split24.drop 4) 255#24 = force3 :=
  (force_spec _ _ _ (snapshot_sound 4 (by decide))).trans rfl

private noncomputable def pull3_2 : ℕ := bitmap_checkpoint%
  greedyPreimage split24[2]! (split24.drop 3) 255#24
    (forcedMask split24[3]! (split24.drop 4) 255#24)

private theorem pull3_2_spec : greedyPreimage split24[2]! (split24.drop 3) 255#24 force3 = pull3_2 :=
  (pull_spec _ _ _ _ (snapshot_sound 3 (by decide))).trans rfl

noncomputable def cachedFourthOn : ℕ := bitmap_checkpoint% split24FourthOn

theorem cachedFourthOn_spec : split24FourthOn = cachedFourthOn := by
  rw [split24FourthOn, preimage_spec, force3_spec, pull3_2_spec]
  rfl

private noncomputable def force4 : ℕ := bitmap_checkpoint% forcedMask split24[4]! (split24.drop 5) 255#24

private theorem force4_spec : forcedMask split24[4]! (split24.drop 5) 255#24 = force4 :=
  (force_spec _ _ _ (snapshot_sound 5 (by decide))).trans rfl

private noncomputable def pull4_3 : ℕ := bitmap_checkpoint%
  greedyPreimage split24[3]! (split24.drop 4) 255#24
    (forcedMask split24[4]! (split24.drop 5) 255#24)

private theorem pull4_3_spec : greedyPreimage split24[3]! (split24.drop 4) 255#24 force4 = pull4_3 :=
  (pull_spec _ _ _ _ (snapshot_sound 4 (by decide))).trans rfl

private noncomputable def pull4_2 : ℕ := bitmap_checkpoint%
  greedyPreimage split24[2]! (split24.drop 3) 255#24
    (greedyPreimage split24[3]! (split24.drop 4) 255#24
      (forcedMask split24[4]! (split24.drop 5) 255#24))

private theorem pull4_2_spec : greedyPreimage split24[2]! (split24.drop 3) 255#24 pull4_3 = pull4_2 :=
  (pull_spec _ _ _ _ (snapshot_sound 3 (by decide))).trans rfl

noncomputable def cachedFifthOn : ℕ := bitmap_checkpoint% split24FifthOn

theorem cachedFifthOn_spec : split24FifthOn = cachedFifthOn := by
  rw [split24FifthOn, preimage_spec, force4_spec, pull4_3_spec, pull4_2_spec]
  rfl

end Rubik.Cube.Slotnet61
