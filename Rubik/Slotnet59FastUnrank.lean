module

public import Rubik.Slotnet59RankTables
public import Rubik.Slotnet59RankBlocks
import Mathlib.Tactic

/-! Bounded unranking uses the same binomial recurrence with checked
coefficients and a packed natural-number result. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open PackedChoose

def chooseTable : Nat := 0x77b4a3bda518a530837102297006eb000fd00017000014e11a29a3012375066de01c9300604000e7000160000131ae21c6380d3f804f7d0176100532000d200015000011ec1212ed00976803c90012ed00474000be00014000011273e0c4d4069fc02d6c00f24003c9000ab00013000010aaee07c50048840217800bf40033000099000120000105ef604bf8030580182c0094c002a80008800011000010324602cb001f48011100071c0023000078000100000101923019230138d00bbb00555001c7000690000f0000100bbb00d6800bbb007d2003e90016c0005b0000e0000100507006b4006b400507002cb0011e0004e0000d00001001ef003180039c00318001ef000dc000420000c00001000a50014a001ce001ce0014a000a5000370000b000010002d00078000d2000fc000d2000780002d0000a000010000900024000540007e0007e0005400024000090000100001000080001c0003800046000380001c0000800001000000000100007000150002300023000150000700001000000000000001000060000f000140000f000060000100000000000000000001000050000a0000a0000500001000000000000000000000000100004000060000400001000000000000000000000000000001000030000300001000000000000000000000000000000000010000200001000000000000000000000000000000000000000100001000000000000000000000000000000000000000000001

def lookupChoose (n k : Nat) : Nat := rankLookup chooseTable 20 (n * 9 + k)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lookupChoose_checked : ∀ (n : Fin 24) (k : Fin 9),
    lookupChoose n.val k.val = Nat.fast_choose n.val k.val := by
  decide +kernel

theorem lookupChoose_eq (n k : Nat) (hn : n < 24) (hk : k < 9) :
    lookupChoose n k = Nat.fast_choose n k := lookupChoose_checked ⟨n, hn⟩ ⟨k, hk⟩

def fastUnrankNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | n + 1, k + 1, ordinal =>
    let border := lookupChoose n (k + 1)
    if ordinal < border then fastUnrankNat n (k + 1) ordinal
    else (1 <<< n) + fastUnrankNat n k (ordinal - border)

theorem fastUnrankNat_eq (n k ordinal : Nat) (hn : n ≤ 24) (hk : k ≤ 8) :
    fastUnrankNat n k ordinal = (unrankBits n k ordinal).toNat := by
  induction n generalizing k ordinal with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [fastUnrankNat, unrankBits, lookupChoose_eq n (k + 1) (by omega) (by omega)]
      split
      · simp only [BitVec.toNat_cons', Bool.toNat_false, Nat.zero_shiftLeft, Nat.zero_add]
        exact ih _ _ (by omega) hk
      · simp only [BitVec.toNat_cons', Bool.toNat_true]
        rw [ih _ _ (by omega) (by omega)]

def fastUnrankRow (ordinal : Nat) : BitVec 24 :=
  BitVec.ofNat 24 (fastUnrankNat 24 8 ordinal)

theorem fastUnrankRow_eq (ordinal : Nat) : fastUnrankRow ordinal = unrankBits 24 8 ordinal := by
  simp [fastUnrankRow, fastUnrankNat_eq 24 8 ordinal (by decide) (by decide)]

def checkFastWindow (picker : SwitchPicker) (before : Nat → Nat) (after : BitVec 24 → Nat)
    (stage : OneTurnStage) (start count : Nat) : Bool :=
  (List.range count).all fun off =>
    let index := start + off
    if index < rowCount then checkWindowRow picker (before index) after stage (fastUnrankRow index)
    else true

theorem checkFastWindow_eq (picker : SwitchPicker) (before : Nat → Nat) (after : BitVec 24 → Nat)
    (stage : OneTurnStage) (start count : Nat) :
    checkFastWindow picker before after stage start count = checkWindow picker before after stage start count := by
  simp only [checkFastWindow, checkWindow, fastUnrankRow_eq]

def RankBlocks.fastCheck (picker : SwitchPicker) (after : BitVec 24 → Nat)
    (stage : OneTurnStage) : RankBlocks → Bool
  | .empty => true
  | .leaf block => checkFastWindow picker block.bitmap after stage block.start block.rows.size
  | .branch _ left right => left.fastCheck picker after stage && right.fastCheck picker after stage

theorem RankBlocks.fastCheck_eq (picker : SwitchPicker) (after : BitVec 24 → Nat)
    (stage : OneTurnStage) (tree : RankBlocks) :
    tree.fastCheck picker after stage = tree.check picker after stage := by
  induction tree with
  | empty => rfl
  | leaf block => exact checkFastWindow_eq _ _ _ _ _ _
  | branch _ _ _ left right => simp only [fastCheck, RankBlocks.check, left, right]

theorem RankBlocks.fastCheck_branch (picker : SwitchPicker) (after : BitVec 24 → Nat)
    (stage : OneTurnStage) (cut : Nat) (left right : RankBlocks)
    (hl : left.fastCheck picker after stage = true) (hr : right.fastCheck picker after stage = true) :
    (branch cut left right).fastCheck picker after stage = true := by
  simp only [fastCheck, hl, hr, Bool.true_and]

theorem RankBlocks.sound_fastCheck (picker : SwitchPicker) (after : BitVec 24 → Nat)
    (stage : OneTurnStage) (rest : List OneTurnStage) (tree : RankBlocks)
    (previous : BitmapSound after rest) (checked : tree.fastCheck picker after stage = true) :
    BitmapSound (tree.bitmap ∘ rowOrdinal) (stage :: rest) :=
  RankBlocks.sound picker after stage rest tree previous
    ((tree.fastCheck_eq picker after stage) ▸ checked)

end Rubik.Cube.Slotnet59
