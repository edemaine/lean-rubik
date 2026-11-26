module

public import Rubik.OddHTMKernelDepthFiveMHNBFamilyRepairs
public import Rubik.OddHTMKernelFastRepairLanes
import Mathlib.Tactic

/-! Reuse the saved words at the remaining points whose subgroup routes span two radii. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbiTailWords0 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 5183 0x1051160405a76182621c904354148533,
  decodePackedCosetRepairWord 6993 0xf35c80405a762c8622201491305c133,
  decodePackedCosetRepairWord 6993 0xf35cc0405a761a068202d411305c133,
  decodePackedCosetRepairWord 6993 0xf35ce0405a762c8b6a0904050158513,
  decodePackedCosetRepairWord 6993 0xf35d20405a761a068202d4113030513,
  decodePackedCosetRepairWord 6993 0xf35d40405a761a0b2242d4113030513,
  decodePackedCosetRepairWord 8148 0x76e640405a761c860ac87826015b533,
  decodePackedCosetRepairWord 8148 0x76e680405a761c8609a0a2249033533,
  decodePackedCosetRepairWord 8148 0x76e6a0405a761c860a02782c9033533,
  decodePackedCosetRepairWord 8148 0x76e760405a761c8b8242a6ac2d59113,
  decodePackedCosetRepairWord 8793 0x8d0240405a7619a8235614b564440d3,
  decodePackedCosetRepairWord 8807 0xc3eb204060a7182621c904354148533,
  decodePackedCosetRepairWord 8807 0xcb3ee0405a762828818886ac8d4b553,
  decodePackedCosetRepairWord 9025 0x8862e04060a719a8098260a48b82093,
  decodePackedCosetRepairWord 11560 0x12f3a004060a72886691a13c0cd510d3,
  decodePackedCosetRepairWord 11560 0x12f3a204060a72886691a13c10154113,
  decodePackedCosetRepairWord 13727 0x2d1ea0405a7619b0411a609e01219b3,
  decodePackedCosetRepairWord 13727 0x2d1ec0405a7619b0411a90b60a6a5b3,
  decodePackedCosetRepairWord 13727 0x2d1ee0405a7611214348d4c0ed44033,
  decodePackedCosetRepairWord 13727 0x2d1f00405a7610cd3c16d234c15c033,
  decodePackedCosetRepairWord 13727 0x2d1f20405a762c24491a880487221b3
]

private theorem mhnbiTailWords0_checked :
    mhnbiTailWords0.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 0) 20) = true := by
  decide +kernel

def mhnbiTailWords1 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 17529 0xd41b00405a7610c14416169c90404f3,
  decodePackedCosetRepairWord 18468 0x536ac0405a761a096a42b221a15c133,
  decodePackedCosetRepairWord 18479 0x38bc404060a72886818882350d43553,
  decodePackedCosetRepairWord 24044 0x12f9b40405a761c2882c2d825ab82833,
  decodePackedCosetRepairWord 25017 0x1ea2e0405a7621a66a1ab2249033533,
  decodePackedCosetRepairWord 26577 0x1322c00405a76202682e086982b0b4d3,
  decodePackedCosetRepairWord 26577 0x1322ca0405a76202b21a086982669173,
  decodePackedCosetRepairWord 26577 0x1322cc0405a76202b22c8809a060b4d3,
  decodePackedCosetRepairWord 27260 0x2a58c0405a7624866a090404c14b4d3,
  decodePackedCosetRepairWord 28016 0xb95ac0405a7611414b601440c4484f3,
  decodePackedCosetRepairWord 28785 0xa7c8a0405a761c8b821aa8110430533,
  decodePackedCosetRepairWord 29374 0x398640405a7624290b6096a6066a033,
  decodePackedCosetRepairWord 29374 0x398680405a76112433490485100b433,
  decodePackedCosetRepairWord 29374 0x3986a0405a7640892202d22c2823613,
  decodePackedCosetRepairWord 29374 0x3986c0405a76110d305a44c1300b433,
  decodePackedCosetRepairWord 29374 0x3986e0405a762428804888202b6a033,
  decodePackedCosetRepairWord 29374 0x398700405a76112433490441300b433,
  decodePackedCosetRepairWord 29374 0x398740405a762208236082242b6a033,
  decodePackedCosetRepairWord 29374 0x398760405a7624290b6080a4860a433,
  decodePackedCosetRepairWord 31276 0x5eb800405a7611015b5013111030533,
  decodePackedCosetRepairWord 31295 0x1133640405a761c890c1013413059153
]

private theorem mhnbiTailWords1_checked :
    mhnbiTailWords1.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 0) 20) = true := by
  decide +kernel

def mhnbiTailWords2 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 37876 0x2f4600405a7621ab81da1334e443533,
  decodePackedCosetRepairWord 37876 0x2f4640405a7621a60a8305c14449113,
  decodePackedCosetRepairWord 37876 0x2f4660405a7621ab81da14c0e45b533,
  decodePackedCosetRepairWord 37876 0x2f4680405a7621a609c8d440e431113,
  decodePackedCosetRepairWord 37876 0x2f46c0405a7621a609c8d440e45b533,
  decodePackedCosetRepairWord 37876 0x2f4740405a7621a609c8d310f041113,
  decodePackedCosetRepairWord 39302 0x183840405a76220b804886ac2d34133,
  decodePackedCosetRepairWord 39985 0x481600405a7629ab690e15860a82093,
  decodePackedCosetRepairWord 39985 0x481620405a761e060b4f05c08a22493,
  decodePackedCosetRepairWord 39985 0x481640405a761e060b4f03060a82093,
  decodePackedCosetRepairWord 39985 0x481660405a761e0b805415860a82093,
  decodePackedCosetRepairWord 39985 0x4816c0405a761e060b54d5b42722493,
  decodePackedCosetRepairWord 39985 0x481700405a761e0b804e4591a782093,
  decodePackedCosetRepairWord 39985 0x481760405a7629ab69144591a782093,
  decodePackedCosetRepairWord 40031 0xc7c020405a762086225a62260458513,
  decodePackedCosetRepairWord 40031 0xc7c040405a76208b6a4266a48d5c133,
  decodePackedCosetRepairWord 40031 0xc7c0a0405a7620862202b0a5a134133,
  decodePackedCosetRepairWord 40031 0xc7c120405a76208b6a42b0a5a134133,
  decodePackedCosetRepairWord 40031 0xd60240405a76208b82026241645c133
]

private theorem mhnbiTailWords2_checked :
    mhnbiTailWords2.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 0) 20) = true := by
  decide +kernel

def mhnbiTailWords : List CosetSolutionWord := mhnbiTailWords0 ++ mhnbiTailWords1 ++ mhnbiTailWords2

private theorem mhnbiTailWords_checked :
    mhnbiTailWords.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 0) 20) = true := by
  simp only [mhnbiTailWords, List.all_append, mhnbiTailWords0_checked, mhnbiTailWords1_checked, mhnbiTailWords2_checked, Bool.and_self]

def mhnbgTailWords0 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 5183 0x1051160305a76182621c904354148533,
  decodePackedCosetRepairWord 6993 0xf35c80305a762c8622201491305c133,
  decodePackedCosetRepairWord 6993 0xf35cc0305a761a068202d411305c133,
  decodePackedCosetRepairWord 6993 0xf35ce0305a762c8b6a0904050158513,
  decodePackedCosetRepairWord 6993 0xf35d20305a761a068202d4113030513,
  decodePackedCosetRepairWord 6993 0xf35d40305a761a0b2242d4113030513,
  decodePackedCosetRepairWord 8148 0x76e640305a761c860ac87826015b533,
  decodePackedCosetRepairWord 8148 0x76e680305a761c8609a0a2249033533,
  decodePackedCosetRepairWord 8148 0x76e6a0305a761c860a02782c9033533,
  decodePackedCosetRepairWord 8148 0x76e760305a761c8b8242a6ac2d59113,
  decodePackedCosetRepairWord 8793 0x8d0240305a7619a8235614b564440d3,
  decodePackedCosetRepairWord 8807 0xc3eb203060a7182621c904354148533,
  decodePackedCosetRepairWord 8807 0xcb3ee0305a762828818886ac8d4b553,
  decodePackedCosetRepairWord 9025 0x8862e03060a719a8098260a48b82093,
  decodePackedCosetRepairWord 11560 0x12f3a003060a72886691a13c0cd510d3,
  decodePackedCosetRepairWord 11560 0x12f3a203060a72886691a13c10154113,
  decodePackedCosetRepairWord 13727 0x2d1ea0305a7619b0411a609e01219b3,
  decodePackedCosetRepairWord 13727 0x2d1ec0305a7619b0411a90b60a6a5b3,
  decodePackedCosetRepairWord 13727 0x2d1ee0305a7611214348d4c0ed44033,
  decodePackedCosetRepairWord 13727 0x2d1f00305a7610cd3c16d234c15c033,
  decodePackedCosetRepairWord 13727 0x2d1f20305a762c24491a880487221b3
]

private theorem mhnbgTailWords0_checked :
    mhnbgTailWords0.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 1) 20) = true := by
  decide +kernel

def mhnbgTailWords1 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 17529 0xd41b00305a7610c14416169c90404f3,
  decodePackedCosetRepairWord 18468 0x536ac0305a761a096a42b221a15c133,
  decodePackedCosetRepairWord 18479 0x38bc403060a72886818882350d43553,
  decodePackedCosetRepairWord 24044 0x12f9b40305a761c2882c2d825ab82833,
  decodePackedCosetRepairWord 25017 0x1ea2e0305a7621a66a1ab2249033533,
  decodePackedCosetRepairWord 26577 0x1322c00305a76202682e086982b0b4d3,
  decodePackedCosetRepairWord 26577 0x1322ca0305a76202b21a086982669173,
  decodePackedCosetRepairWord 26577 0x1322cc0305a76202b22c8809a060b4d3,
  decodePackedCosetRepairWord 27260 0x2a58c0305a7624866a090404c14b4d3,
  decodePackedCosetRepairWord 28016 0xb95ac0305a7611414b601440c4484f3,
  decodePackedCosetRepairWord 28785 0xa7c8a0305a761c8b821aa8110430533,
  decodePackedCosetRepairWord 29374 0x398640305a7624290b6096a6066a033,
  decodePackedCosetRepairWord 29374 0x398680305a76112433490485100b433,
  decodePackedCosetRepairWord 29374 0x3986a0305a7640892202d22c2823613,
  decodePackedCosetRepairWord 29374 0x3986c0305a76110d305a44c1300b433,
  decodePackedCosetRepairWord 29374 0x3986e0305a762428804888202b6a033,
  decodePackedCosetRepairWord 29374 0x398700305a76112433490441300b433,
  decodePackedCosetRepairWord 29374 0x398740305a762208236082242b6a033,
  decodePackedCosetRepairWord 29374 0x398760305a7624290b6080a4860a433,
  decodePackedCosetRepairWord 31276 0x5eb800305a7611015b5013111030533,
  decodePackedCosetRepairWord 31295 0x1133640305a761c890c1013413059153
]

private theorem mhnbgTailWords1_checked :
    mhnbgTailWords1.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 1) 20) = true := by
  decide +kernel

def mhnbgTailWords2 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 37876 0x2f4600305a7621ab81da1334e443533,
  decodePackedCosetRepairWord 37876 0x2f4640305a7621a60a8305c14449113,
  decodePackedCosetRepairWord 37876 0x2f4660305a7621ab81da14c0e45b533,
  decodePackedCosetRepairWord 37876 0x2f4680305a7621a609c8d440e431113,
  decodePackedCosetRepairWord 37876 0x2f46c0305a7621a609c8d440e45b533,
  decodePackedCosetRepairWord 37876 0x2f4740305a7621a609c8d310f041113,
  decodePackedCosetRepairWord 39302 0x183840305a76220b804886ac2d34133,
  decodePackedCosetRepairWord 39985 0x481600305a7629ab690e15860a82093,
  decodePackedCosetRepairWord 39985 0x481620305a761e060b4f05c08a22493,
  decodePackedCosetRepairWord 39985 0x481640305a761e060b4f03060a82093,
  decodePackedCosetRepairWord 39985 0x481660305a761e0b805415860a82093,
  decodePackedCosetRepairWord 39985 0x4816c0305a761e060b54d5b42722493,
  decodePackedCosetRepairWord 39985 0x481700305a761e0b804e4591a782093,
  decodePackedCosetRepairWord 39985 0x481760305a7629ab69144591a782093,
  decodePackedCosetRepairWord 40031 0xc7c020305a762086225a62260458513,
  decodePackedCosetRepairWord 40031 0xc7c040305a76208b6a4266a48d5c133,
  decodePackedCosetRepairWord 40031 0xc7c0a0305a7620862202b0a5a134133,
  decodePackedCosetRepairWord 40031 0xc7c120305a76208b6a42b0a5a134133,
  decodePackedCosetRepairWord 40031 0xd60240305a76208b82026241645c133
]

private theorem mhnbgTailWords2_checked :
    mhnbgTailWords2.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 1) 20) = true := by
  decide +kernel

def mhnbgTailWords : List CosetSolutionWord := mhnbgTailWords0 ++ mhnbgTailWords1 ++ mhnbgTailWords2

private theorem mhnbgTailWords_checked :
    mhnbgTailWords.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 1) 20) = true := by
  simp only [mhnbgTailWords, List.all_append, mhnbgTailWords0_checked, mhnbgTailWords1_checked, mhnbgTailWords2_checked, Bool.and_self]

def mhnbFamilyTailWords (m : Fin 2) : List CosetSolutionWord :=
  (#v[mhnbiTailWords, mhnbgTailWords] : Vector (List CosetSolutionWord) 2)[m.val]

theorem mhnbFamilyTailWords_checked (m : Fin 2) :
    (mhnbFamilyTailWords m).all (CosetSolutionWord.check (mhnbFamilyUndo m) 20) = true := by
  rw [← CosetSolutionWord.checkBitPlanes_eq]
  fin_cases m
  · exact mhnbiTailWords_checked
  · exact mhnbgTailWords_checked

def mhnbAllRepairWords (m : Fin 2) : List CosetSolutionWord :=
  mhnbFamilyRepairWords m ++ mhnbFamilyTailWords m

theorem mhnbAllRepairWords_sound (m : Fin 2) (corner : Fin 40320) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner (CosetSolutionWord.rows (mhnbAllRepairWords m) corner) :=
  CosetSolutionWord.rows_sound (mhnbFamilyUndo_correct m)
    (by simp only [mhnbAllRepairWords, List.all_append, mhnbFamilyRepairWords_checked,
      mhnbFamilyTailWords_checked, Bool.and_self]) corner

theorem mhnbAllRepairPositions_eq (m : Fin 2) :
    (mhnbAllRepairWords m).map CosetSolutionWord.position =
      (mhnbAllRepairWords 0).map CosetSolutionWord.position := by
  fin_cases m
  · rfl
  · decide +kernel

def mhnbAllRepairLanes (corner : Fin 40320) : Fin 24 → Nat :=
  cosetRepairLaneFast ((mhnbAllRepairWords 0).map CosetSolutionWord.position) corner

theorem mhnbAllRepairLanes_sound (m : Fin 2) (corner : Fin 40320) :
    RawCosetLaneSound (mhnbFamilyPosition m) 20 corner (mhnbAllRepairLanes corner) := by
  intro g hc marked
  unfold mhnbAllRepairLanes at marked
  rw [← mhnbAllRepairPositions_eq m, cosetRepairLaneFast_eq] at marked
  apply cosetRepairLane_sound _ g hc marked
  simpa only [CosetSolutionWord.rows, List.map_map, Function.comp_def] using
    mhnbAllRepairWords_sound m corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
