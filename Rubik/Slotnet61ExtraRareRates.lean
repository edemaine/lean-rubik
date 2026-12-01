module

public import Rubik.Slotnet61BitmapCheckpoints
public import Rubik.Slotnet61RareRates
import Mathlib.Tactic

/-! Certified rates for the additional sparse choices. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Network


private def lower (w bits : ℕ) : ℕ := bits % (1 <<< (2 ^ w))
private def upper (w bits : ℕ) : ℕ := bits >>> (2 ^ w)

private theorem join_card {w bits a b : ℕ}
    (ha : bitmapCard w (lower w bits) = a) (hb : bitmapCard w (upper w bits) = b) :
    bitmapCard (w + 1) bits = a + b := by
  have hz (n : ℕ) : bitmapCard n 0 = 0 := by cases n <;> rfl
  have he : bitmapCard (w + 1) bits = bitmapCard w (lower w bits) + bitmapCard w (upper w bits) := by
    by_cases h : bits = 0
    · simp [h, lower, upper, hz]
    · simp only [bitmapCard, h, ite_false, lower, upper]
  rw [he, ha, hb]

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem thirdAllLLLL : bitmapCard 20 ((lower 20 (lower 21 (lower 22 (lower 23 cachedThirdOn))))) = 12016 := by
  decide +kernel

private theorem thirdAllLLLR : bitmapCard 20 ((upper 20 (lower 21 (lower 22 (lower 23 cachedThirdOn))))) = 6289 := by
  decide +kernel

private theorem thirdAllLLL : bitmapCard 21 ((lower 21 (lower 22 (lower 23 cachedThirdOn)))) = 18305 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllLLLL thirdAllLLLR

private theorem thirdAllLLRL : bitmapCard 20 ((lower 20 (upper 21 (lower 22 (lower 23 cachedThirdOn))))) = 6770 := by
  decide +kernel

private theorem thirdAllLLRR : bitmapCard 20 ((upper 20 (upper 21 (lower 22 (lower 23 cachedThirdOn))))) = 2440 := by
  decide +kernel

private theorem thirdAllLLR : bitmapCard 21 ((upper 21 (lower 22 (lower 23 cachedThirdOn)))) = 9210 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllLLRL thirdAllLLRR

private theorem thirdAllLL : bitmapCard 22 ((lower 22 (lower 23 cachedThirdOn))) = 27515 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllLLL thirdAllLLR

private theorem thirdAllLRLL : bitmapCard 20 ((lower 20 (lower 21 (upper 22 (lower 23 cachedThirdOn))))) = 9188 := by
  decide +kernel

private theorem thirdAllLRLR : bitmapCard 20 ((upper 20 (lower 21 (upper 22 (lower 23 cachedThirdOn))))) = 3522 := by
  decide +kernel

private theorem thirdAllLRL : bitmapCard 21 ((lower 21 (upper 22 (lower 23 cachedThirdOn)))) = 12710 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllLRLL thirdAllLRLR

private theorem thirdAllLRRL : bitmapCard 20 ((lower 20 (upper 21 (upper 22 (lower 23 cachedThirdOn))))) = 5543 := by
  decide +kernel

private theorem thirdAllLRRR : bitmapCard 20 ((upper 20 (upper 21 (upper 22 (lower 23 cachedThirdOn))))) = 1446 := by
  decide +kernel

private theorem thirdAllLRR : bitmapCard 21 ((upper 21 (upper 22 (lower 23 cachedThirdOn)))) = 6989 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllLRRL thirdAllLRRR

private theorem thirdAllLR : bitmapCard 22 ((upper 22 (lower 23 cachedThirdOn))) = 19699 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllLRL thirdAllLRR

private theorem thirdAllL : bitmapCard 23 ((lower 23 cachedThirdOn)) = 47214 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllLL thirdAllLR

private theorem thirdAllRLLL : bitmapCard 20 ((lower 20 (lower 21 (lower 22 (upper 23 cachedThirdOn))))) = 6025 := by
  decide +kernel

private theorem thirdAllRLLR : bitmapCard 20 ((upper 20 (lower 21 (lower 22 (upper 23 cachedThirdOn))))) = 3196 := by
  decide +kernel

private theorem thirdAllRLL : bitmapCard 21 ((lower 21 (lower 22 (upper 23 cachedThirdOn)))) = 9221 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllRLLL thirdAllRLLR

private theorem thirdAllRLRL : bitmapCard 20 ((lower 20 (upper 21 (lower 22 (upper 23 cachedThirdOn))))) = 3268 := by
  decide +kernel

private theorem thirdAllRLRR : bitmapCard 20 ((upper 20 (upper 21 (lower 22 (upper 23 cachedThirdOn))))) = 1383 := by
  decide +kernel

private theorem thirdAllRLR : bitmapCard 21 ((upper 21 (lower 22 (upper 23 cachedThirdOn)))) = 4651 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllRLRL thirdAllRLRR

private theorem thirdAllRL : bitmapCard 22 ((lower 22 (upper 23 cachedThirdOn))) = 13872 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllRLL thirdAllRLR

private theorem thirdAllRRLL : bitmapCard 20 ((lower 20 (lower 21 (upper 22 (upper 23 cachedThirdOn))))) = 3340 := by
  decide +kernel

private theorem thirdAllRRLR : bitmapCard 20 ((upper 20 (lower 21 (upper 22 (upper 23 cachedThirdOn))))) = 1110 := by
  decide +kernel

private theorem thirdAllRRL : bitmapCard 21 ((lower 21 (upper 22 (upper 23 cachedThirdOn)))) = 4450 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllRRLL thirdAllRRLR

private theorem thirdAllRRRL : bitmapCard 20 ((lower 20 (upper 21 (upper 22 (upper 23 cachedThirdOn))))) = 1632 := by
  decide +kernel

private theorem thirdAllRRRR : bitmapCard 20 ((upper 20 (upper 21 (upper 22 (upper 23 cachedThirdOn))))) = 403 := by
  decide +kernel

private theorem thirdAllRRR : bitmapCard 21 ((upper 21 (upper 22 (upper 23 cachedThirdOn)))) = 2035 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllRRRL thirdAllRRRR

private theorem thirdAllRR : bitmapCard 22 ((upper 22 (upper 23 cachedThirdOn))) = 6485 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllRRL thirdAllRRR

private theorem thirdAllR : bitmapCard 23 ((upper 23 cachedThirdOn)) = 20357 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllRL thirdAllRR

private theorem thirdAll : bitmapCard 24 (cachedThirdOn) = 67571 := by
  simpa only [Nat.reduceAdd] using join_card thirdAllL thirdAllR

theorem split24_third_on_card : bitmapCard 24 split24ThirdOn = 67571 :=
  (congrArg (bitmapCard 24) cachedThirdOn_spec).trans thirdAll

private theorem fourthAllLLLL : bitmapCard 20 (lower 20 (lower 21 (lower 22 (lower 23 (cachedFourthOn))))) = 29466 := by
  decide +kernel

private theorem fourthAllLLLR : bitmapCard 20 (upper 20 (lower 21 (lower 22 (lower 23 (cachedFourthOn))))) = 16657 := by
  decide +kernel

private theorem fourthAllLLL : bitmapCard 21 (lower 21 (lower 22 (lower 23 (cachedFourthOn)))) = 46123 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllLLLL fourthAllLLLR

private theorem fourthAllLLRL : bitmapCard 20 (lower 20 (upper 21 (lower 22 (lower 23 (cachedFourthOn))))) = 17018 := by
  decide +kernel

private theorem fourthAllLLRR : bitmapCard 20 (upper 20 (upper 21 (lower 22 (lower 23 (cachedFourthOn))))) = 7205 := by
  decide +kernel

private theorem fourthAllLLR : bitmapCard 21 (upper 21 (lower 22 (lower 23 (cachedFourthOn)))) = 24223 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllLLRL fourthAllLLRR

private theorem fourthAllLL : bitmapCard 22 (lower 22 (lower 23 (cachedFourthOn))) = 70346 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllLLL fourthAllLLR

private theorem fourthAllLRLL : bitmapCard 20 (lower 20 (lower 21 (upper 22 (lower 23 (cachedFourthOn))))) = 19539 := by
  decide +kernel

private theorem fourthAllLRLR : bitmapCard 20 (upper 20 (lower 21 (upper 22 (lower 23 (cachedFourthOn))))) = 8894 := by
  decide +kernel

private theorem fourthAllLRL : bitmapCard 21 (lower 21 (upper 22 (lower 23 (cachedFourthOn)))) = 28433 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllLRLL fourthAllLRLR

private theorem fourthAllLRRL : bitmapCard 20 (lower 20 (upper 21 (upper 22 (lower 23 (cachedFourthOn))))) = 9784 := by
  decide +kernel

private theorem fourthAllLRRR : bitmapCard 20 (upper 20 (upper 21 (upper 22 (lower 23 (cachedFourthOn))))) = 3163 := by
  decide +kernel

private theorem fourthAllLRR : bitmapCard 21 (upper 21 (upper 22 (lower 23 (cachedFourthOn)))) = 12947 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllLRRL fourthAllLRRR

private theorem fourthAllLR : bitmapCard 22 (upper 22 (lower 23 (cachedFourthOn))) = 41380 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllLRL fourthAllLRR

private theorem fourthAllL : bitmapCard 23 (lower 23 (cachedFourthOn)) = 111726 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllLL fourthAllLR

private theorem fourthAllRLLL : bitmapCard 20 (lower 20 (lower 21 (lower 22 (upper 23 (cachedFourthOn))))) = 16462 := by
  decide +kernel

private theorem fourthAllRLLR : bitmapCard 20 (upper 20 (lower 21 (lower 22 (upper 23 (cachedFourthOn))))) = 8151 := by
  decide +kernel

private theorem fourthAllRLL : bitmapCard 21 (lower 21 (lower 22 (upper 23 (cachedFourthOn)))) = 24613 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllRLLL fourthAllRLLR

private theorem fourthAllRLRL : bitmapCard 20 (lower 20 (upper 21 (lower 22 (upper 23 (cachedFourthOn))))) = 8270 := by
  decide +kernel

private theorem fourthAllRLRR : bitmapCard 20 (upper 20 (upper 21 (lower 22 (upper 23 (cachedFourthOn))))) = 3120 := by
  decide +kernel

private theorem fourthAllRLR : bitmapCard 21 (upper 21 (lower 22 (upper 23 (cachedFourthOn)))) = 11390 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllRLRL fourthAllRLRR

private theorem fourthAllRL : bitmapCard 22 (lower 22 (upper 23 (cachedFourthOn))) = 36003 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllRLL fourthAllRLR

private theorem fourthAllRRLL : bitmapCard 20 (lower 20 (lower 21 (upper 22 (upper 23 (cachedFourthOn))))) = 8576 := by
  decide +kernel

private theorem fourthAllRRLR : bitmapCard 20 (upper 20 (lower 21 (upper 22 (upper 23 (cachedFourthOn))))) = 3080 := by
  decide +kernel

private theorem fourthAllRRL : bitmapCard 21 (lower 21 (upper 22 (upper 23 (cachedFourthOn)))) = 11656 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllRRLL fourthAllRRLR

private theorem fourthAllRRRL : bitmapCard 20 (lower 20 (upper 21 (upper 22 (upper 23 (cachedFourthOn))))) = 3598 := by
  decide +kernel

private theorem fourthAllRRRR : bitmapCard 20 (upper 20 (upper 21 (upper 22 (upper 23 (cachedFourthOn))))) = 967 := by
  decide +kernel

private theorem fourthAllRRR : bitmapCard 21 (upper 21 (upper 22 (upper 23 (cachedFourthOn)))) = 4565 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllRRRL fourthAllRRRR

private theorem fourthAllRR : bitmapCard 22 (upper 22 (upper 23 (cachedFourthOn))) = 16221 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllRRL fourthAllRRR

private theorem fourthAllR : bitmapCard 23 (upper 23 (cachedFourthOn)) = 52224 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllRL fourthAllRR

private theorem fourthAll : bitmapCard 24 (cachedFourthOn) = 163950 := by
  simpa only [Nat.reduceAdd] using join_card fourthAllL fourthAllR

theorem split24_fourth_on_card : bitmapCard 24 split24FourthOn = 163950 :=
  (congrArg (bitmapCard 24) cachedFourthOn_spec).trans fourthAll

private theorem fifthAllLLLL : bitmapCard 20 (lower 20 (lower 21 (lower 22 (lower 23 (cachedFifthOn))))) = 42000 := by
  decide +kernel

private theorem fifthAllLLLR : bitmapCard 20 (upper 20 (lower 21 (lower 22 (lower 23 (cachedFifthOn))))) = 26364 := by
  decide +kernel

private theorem fifthAllLLL : bitmapCard 21 (lower 21 (lower 22 (lower 23 (cachedFifthOn)))) = 68364 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllLLLL fifthAllLLLR

private theorem fifthAllLLRL : bitmapCard 20 (lower 20 (upper 21 (lower 22 (lower 23 (cachedFifthOn))))) = 32331 := by
  decide +kernel

private theorem fifthAllLLRR : bitmapCard 20 (upper 20 (upper 21 (lower 22 (lower 23 (cachedFifthOn))))) = 16640 := by
  decide +kernel

private theorem fifthAllLLR : bitmapCard 21 (upper 21 (lower 22 (lower 23 (cachedFifthOn)))) = 48971 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllLLRL fifthAllLLRR

private theorem fifthAllLL : bitmapCard 22 (lower 22 (lower 23 (cachedFifthOn))) = 117335 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllLLL fifthAllLLR

private theorem fifthAllLRLL : bitmapCard 20 (lower 20 (lower 21 (upper 22 (lower 23 (cachedFifthOn))))) = 24483 := by
  decide +kernel

private theorem fifthAllLRLR : bitmapCard 20 (upper 20 (lower 21 (upper 22 (lower 23 (cachedFifthOn))))) = 11872 := by
  decide +kernel

private theorem fifthAllLRL : bitmapCard 21 (lower 21 (upper 22 (lower 23 (cachedFifthOn)))) = 36355 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllLRLL fifthAllLRLR

private theorem fifthAllLRRL : bitmapCard 20 (lower 20 (upper 21 (upper 22 (lower 23 (cachedFifthOn))))) = 18283 := by
  decide +kernel

private theorem fifthAllLRRR : bitmapCard 20 (upper 20 (upper 21 (upper 22 (lower 23 (cachedFifthOn))))) = 7013 := by
  decide +kernel

private theorem fifthAllLRR : bitmapCard 21 (upper 21 (upper 22 (lower 23 (cachedFifthOn)))) = 25296 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllLRRL fifthAllLRRR

private theorem fifthAllLR : bitmapCard 22 (upper 22 (lower 23 (cachedFifthOn))) = 61651 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllLRL fifthAllLRR

private theorem fifthAllL : bitmapCard 23 (lower 23 (cachedFifthOn)) = 178986 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllLL fifthAllLR

private theorem fifthAllRLLL : bitmapCard 20 (lower 20 (lower 21 (lower 22 (upper 23 (cachedFifthOn))))) = 21195 := by
  decide +kernel

private theorem fifthAllRLLR : bitmapCard 20 (upper 20 (lower 21 (lower 22 (upper 23 (cachedFifthOn))))) = 9010 := by
  decide +kernel

private theorem fifthAllRLL : bitmapCard 21 (lower 21 (lower 22 (upper 23 (cachedFifthOn)))) = 30205 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllRLLL fifthAllRLLR

private theorem fifthAllRLRL : bitmapCard 20 (lower 20 (upper 21 (lower 22 (upper 23 (cachedFifthOn))))) = 13287 := by
  decide +kernel

private theorem fifthAllRLRR : bitmapCard 20 (upper 20 (upper 21 (lower 22 (upper 23 (cachedFifthOn))))) = 3978 := by
  decide +kernel

private theorem fifthAllRLR : bitmapCard 21 (upper 21 (lower 22 (upper 23 (cachedFifthOn)))) = 17265 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllRLRL fifthAllRLRR

private theorem fifthAllRL : bitmapCard 22 (lower 22 (upper 23 (cachedFifthOn))) = 47470 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllRLL fifthAllRLR

private theorem fifthAllRRLL : bitmapCard 20 (lower 20 (lower 21 (upper 22 (upper 23 (cachedFifthOn))))) = 10842 := by
  decide +kernel

private theorem fifthAllRRLR : bitmapCard 20 (upper 20 (lower 21 (upper 22 (upper 23 (cachedFifthOn))))) = 3600 := by
  decide +kernel

private theorem fifthAllRRL : bitmapCard 21 (lower 21 (upper 22 (upper 23 (cachedFifthOn)))) = 14442 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllRRLL fifthAllRRLR

private theorem fifthAllRRRL : bitmapCard 20 (lower 20 (upper 21 (upper 22 (upper 23 (cachedFifthOn))))) = 6162 := by
  decide +kernel

private theorem fifthAllRRRR : bitmapCard 20 (upper 20 (upper 21 (upper 22 (upper 23 (cachedFifthOn))))) = 1576 := by
  decide +kernel

private theorem fifthAllRRR : bitmapCard 21 (upper 21 (upper 22 (upper 23 (cachedFifthOn)))) = 7738 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllRRRL fifthAllRRRR

private theorem fifthAllRR : bitmapCard 22 (upper 22 (upper 23 (cachedFifthOn))) = 22180 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllRRL fifthAllRRR

private theorem fifthAllR : bitmapCard 23 (upper 23 (cachedFifthOn)) = 69650 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllRL fifthAllRR

private theorem fifthAll : bitmapCard 24 (cachedFifthOn) = 248636 := by
  simpa only [Nat.reduceAdd] using join_card fifthAllL fifthAllR

theorem split24_fifth_on_card : bitmapCard 24 split24FifthOn = 248636 :=
  (congrArg (bitmapCard 24) cachedFifthOn_spec).trans fifthAll
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem split16_second_on_card : bitmapCard 16 split16SecondOn = 2396 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem split16_third_on_card : bitmapCard 16 split16ThirdOn = 4592 := by
  decide +kernel

theorem rate_of_bitmap_card (n bits count : ℕ) (h : bitmapCard n bits = count)
    (hn : 0 < n.choose 8) :
    ((markedMasks n bits).card : ℝ) ≤ (count : ℝ) / n.choose 8 * Fintype.card (EightMask n) := by
  have hn' : 0 < (n.choose 8 : ℝ) := by exact_mod_cast hn
  rw [eightMask_card, div_mul_cancel₀ _ hn'.ne']
  exact_mod_cast (markedMasks_card_le n bits).trans_eq h

end Rubik.Cube.Slotnet61
