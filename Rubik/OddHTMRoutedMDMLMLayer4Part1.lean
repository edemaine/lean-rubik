module

public import Rubik.OddHTMRoutedMDMLMLayer3
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows4_1 : List RawMixedReplayRow := [
  ⟨⟨3094, 0, []⟩,
    ⟨3094, rawLanesWithFallback 3094 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19145)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 18215, 3, false, 6405⟩], 0x1000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨3378, 0, []⟩,
    ⟨3378, rawLanesWithFallback 3378 0 #v[0, (decodePositions 4 0x1ef603c3406ce80adb), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 3962, 4, false, 150⟩, ⟨(some 8), 1978, 0, false, 1978⟩, ⟨(some 9), 33619, 1, false, 1978⟩], 0x301000⟩,
    0⟩,
  ⟨⟨3978, 0, []⟩,
    ⟨3978, rawLanesWithFallback 3978 0 #v[0, (decodePositions 4 0x249a0478c069180a5d), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 3362, 10, false, 150⟩, ⟨(some 8), 3781, 0, true, 2587⟩, ⟨(some 9), 34222, 1, true, 2587⟩], 0x301000⟩,
    0⟩,
  ⟨⟨5176, 0, []⟩,
    ⟨5176, rawLanesWithFallback 5176 0 #v[0, 0, 0, ((Nat.shiftLeft 1 24932)), 0, ((Nat.shiftLeft 1 37988)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24932)), 0, 0, ((Nat.shiftLeft 1 24932) ||| (Nat.shiftLeft 1 37988)), 0, 0, ((Nat.shiftLeft 1 37988)), 0, 0, 0, 0], [⟨(some 2), 5133, 7, false, 1978⟩, ⟨(some 4), 5661, 15, false, 1978⟩, ⟨(some 8), 40024, 6, false, 8152⟩, ⟨(some 9), 8800, 4, false, 8152⟩], 0x400000060000000200000000000000000000010000001000000000⟩,
    0⟩,
  ⟨⟨5217, 0, []⟩,
    ⟨5217, rawLanesWithFallback 5217 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12631)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12631)), 0, 0, 0, 0], [⟨(some 2), 5105, 7, true, 1978⟩, ⟨(some 7), 25347, 11, false, 2587⟩], 0x2000000000000000000000000000000000000000400000000000000⟩,
    0⟩,
  ⟨⟨5378, 0, []⟩,
    ⟨5378, rawLanesWithFallback 5378 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12531)), 0, 0, 0, 0], [⟨(some 7), 25664, 11, true, 1978⟩], 0x2000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5441, 0, []⟩,
    ⟨5441, rawLanesWithFallback 5441 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37894)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25030)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 39760, 2, true, 6987⟩, ⟨(some 9), 9064, 10, true, 6987⟩], 0x200000000000000000000010000000000000000⟩,
    0⟩,
  ⟨⟨5854, 0, []⟩,
    ⟨5854, rawLanesWithFallback 5854 0 #v[0, 0, 0, ((Nat.shiftLeft 1 21087)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18995)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 1050, 0, false, 1050⟩], 0x10000000000000000000000000000008000000000⟩,
    0⟩,
  ⟨⟨5996, 0, []⟩,
    ⟨5996, rawLanesWithFallback 5996 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 21347)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21347)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9932, 1, false, 8204⟩, ⟨(some 7), 26157, 1, true, 6405⟩], 0x100000000000000000000001000000000000⟩,
    0⟩,
  ⟨⟨6113, 0, []⟩,
    ⟨6113, rawLanesWithFallback 6113 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x123d423e4c2ae18501b), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6390, 5, true, 2587⟩, ⟨(some 1), 10430, 11, false, 1978⟩, ⟨(some 8), 36276, 3, false, 1891⟩, ⟨(some 9), 7301, 13, false, 3094⟩], 0xc0c00000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6117, 0, []⟩,
    ⟨6117, rawLanesWithFallback 6117 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21196) ||| (Nat.shiftLeft 1 26380)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9639, 0, false, 9639⟩], 0x1000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6346, 0, []⟩,
    ⟨6346, rawLanesWithFallback 6346 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21221)), 0, 0, ((Nat.shiftLeft 1 32362)), 0], [⟨(some 2), 9250, 1, false, 2587⟩, ⟨(some 7), 26500, 4, false, 2587⟩], 0x400000000100000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6405, 0, []⟩,
    ⟨6405, rawLanesWithFallback 6405 0 #v[0, ((Nat.shiftLeft 1 21088)), 0, 0, ((Nat.shiftLeft 1 21088)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21088)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12729) ||| (Nat.shiftLeft 1 20481) ||| (Nat.shiftLeft 1 31713))], [⟨none, 6405, 0, false, 6405⟩, ⟨(some 0), 6097, 3, false, 3094⟩, ⟨(some 2), 8800, 4, false, 8152⟩, ⟨(some 7), 26588, 1, false, 17612⟩], 0x204000000000000000000000000000100000000000000000000000100000004000⟩,
    0⟩,
  ⟨⟨6615, 0, []⟩,
    ⟨6615, rawLanesWithFallback 6615 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23719) ||| (Nat.shiftLeft 1 39175)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 38870, 1, false, 6987⟩, ⟨(some 9), 6987, 0, false, 6987⟩], 0x60000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6814, 0, []⟩,
    ⟨6814, rawLanesWithFallback 6814 0 #v[0, 0, 0, ((Nat.shiftLeft 1 23359)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18124) ||| (Nat.shiftLeft 1 23359)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 9639, 0, false, 9639⟩, ⟨(some 5), 1891, 0, false, 1891⟩], 0x2000000000000000000000000000000000008000000000⟩,
    0⟩,
  ⟨⟨6955, 0, []⟩,
    ⟨6955, rawLanesWithFallback 6955 0 #v[0, ((Nat.shiftLeft 1 23627)), 0, ((Nat.shiftLeft 1 23624)), ((Nat.shiftLeft 1 23627)), 0, ((Nat.shiftLeft 1 23627)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23627)), 0, ((Nat.shiftLeft 1 23621)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6987, 0, false, 6987⟩, ⟨(some 1), 11275, 9, false, 6987⟩, ⟨(some 2), 6128, 15, false, 299⟩, ⟨(some 3), 9064, 10, true, 6987⟩, ⟨(some 4), 9813, 10, true, 7169⟩, ⟨(some 6), 21943, 4, true, 6987⟩], 0x1000008000000000000002000002000400008000⟩,
    0⟩,
  ⟨⟨6987, 0, []⟩,
    ⟨6987, rawLanesWithFallback 6987 0 #v[0, ((Nat.shiftLeft 1 23723)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23723)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 8800, 4, false, 8152⟩, ⟨(some 6), 22089, 7, false, 8152⟩], 0x2000000000000008000⟩,
    0⟩,
  ⟨⟨7169, 0, []⟩,
    ⟨7169, rawLanesWithFallback 7169 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 23171)), 0, ((Nat.shiftLeft 1 23171)), ((Nat.shiftLeft 1 23051) ||| (Nat.shiftLeft 1 23165)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6774, 5, true, 299⟩, ⟨(some 1), 11489, 11, false, 7169⟩, ⟨(some 4), 9932, 1, false, 8204⟩, ⟨(some 6), 22283, 4, true, 6405⟩], 0xc2000002000000000000⟩,
    0⟩,
  ⟨⟨7397, 0, []⟩,
    ⟨7397, rawLanesWithFallback 7397 0 #v[0, 0, 0, ((Nat.shiftLeft 1 24907)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 7301, 13, false, 3094⟩], 0x1000000000⟩,
    0⟩,
  ⟨⟨7729, 0, []⟩,
    ⟨7729, rawLanesWithFallback 7729 0 #v[0, 0, 0, ((Nat.shiftLeft 1 22317)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22961)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 9813, 10, true, 7169⟩, ⟨(some 1), 12777, 14, true, 7169⟩], 0x10000000000000000000400000000⟩,
    0⟩,
  ⟨⟨7907, 0, []⟩,
    ⟨7907, rawLanesWithFallback 7907 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xfba61f70034f7055c3), 0, 0], [⟨(some 0), 9639, 0, false, 9639⟩, ⟨(some 8), 37705, 3, true, 2587⟩, ⟨(some 9), 6390, 5, true, 2587⟩], 0x3010000000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨7911, 0, []⟩,
    ⟨7911, rawLanesWithFallback 7911 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22516) ||| (Nat.shiftLeft 1 39780)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 37721, 1, false, 6405⟩, ⟨(some 9), 6405, 0, false, 6405⟩], 0x60000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨8143, 0, []⟩,
    ⟨8143, rawLanesWithFallback 8143 0 #v[((Nat.shiftLeft 1 24232)), 0, 0, ((Nat.shiftLeft 1 24232)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24232)), ((Nat.shiftLeft 1 24232)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24232)), 0], [⟨none, 8143, 0, false, 8143⟩, ⟨(some 0), 8800, 4, false, 8152⟩, ⟨(some 1), 13079, 2, false, 8152⟩, ⟨(some 8), 37103, 3, false, 8152⟩, ⟨(some 9), 8152, 0, false, 8152⟩], 0x800000000000000000000001200000000000000000000000000000400000001⟩,
    0⟩,
  ⟨⟨8791, 0, []⟩,
    ⟨8791, rawLanesWithFallback 8791 0 #v[((Nat.shiftLeft 1 24932) ||| (Nat.shiftLeft 1 33764)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24932)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33764)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24932)), 0, 0, ((Nat.shiftLeft 1 33764)), 0], [⟨(some 0), 8152, 0, false, 8152⟩, ⟨(some 1), 13713, 5, false, 8152⟩, ⟨(some 2), 9392, 13, true, 2587⟩, ⟨(some 4), 6390, 5, true, 2587⟩], 0x80000000040000000000001000000000000000000000000400000000000006⟩,
    0⟩,
  ⟨⟨8929, 0, []⟩,
    ⟨8929, rawLanesWithFallback 8929 0 #v[((Nat.shiftLeft 1 5684) ||| (Nat.shiftLeft 1 24620)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 8613, 2, false, 6405⟩, ⟨(some 1), 13983, 6, false, 6405⟩], 0x6⟩,
    0⟩,
  ⟨⟨9055, 0, []⟩,
    ⟨9055, rawLanesWithFallback 9055 0 #v[((Nat.shiftLeft 1 25028) ||| (Nat.shiftLeft 1 29444)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 8488, 2, false, 6987⟩, ⟨(some 1), 14119, 4, false, 6987⟩], 0x6⟩,
    0⟩,
  ⟨⟨9286, 0, []⟩,
    ⟨9286, rawLanesWithFallback 9286 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24812)), 0, 0, 0, 0], [⟨(some 0), 8261, 2, false, 5996⟩], 0x40000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨9294, 0, []⟩,
    ⟨9294, rawLanesWithFallback 9294 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29009)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24765)), 0, 0, 0, 0], [⟨(some 0), 8249, 2, false, 7169⟩, ⟨(some 1), 14351, 4, false, 7169⟩], 0x40000000000000000000000010000000000000000000000000000⟩,
    0⟩,
  ⟨⟨11705, 0, []⟩,
    ⟨11705, rawLanesWithFallback 11705 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 6 0x4bbf8955712986231bc41bf00ddf), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 11718, 6, true, 1978⟩, ⟨(some 1), 5105, 7, true, 1978⟩, ⟨(some 4), 20108, 0, false, 20108⟩, ⟨(some 8), 13573, 1, true, 1978⟩, ⟨(some 9), 21772, 5, true, 1978⟩], 0xc4c000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨11733, 0, []⟩,
    ⟨11733, rawLanesWithFallback 11733 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x1069e1a19c148f80d5f), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 11689, 4, false, 1978⟩, ⟨(some 1), 5133, 7, false, 1978⟩, ⟨(some 9), 21765, 10, false, 9639⟩], 0x2030000000000000000000000000⟩,
    0⟩,
  ⟨⟨12866, 0, []⟩,
    ⟨12866, rawLanesWithFallback 12866 0 #v[0, 0, 0, ((Nat.shiftLeft 1 26075)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28479)), 0, 0, 0, 0], [⟨(some 3), 37478, 13, false, 1891⟩, ⟨(some 6), 10707, 11, false, 1891⟩], 0x1000000000000000000000000000000000000000000002000000000⟩,
    0⟩,
  ⟨⟨12928, 0, []⟩,
    ⟨12928, rawLanesWithFallback 12928 0 #v[0, ((Nat.shiftLeft 1 28216)), 0, 0, ((Nat.shiftLeft 1 28216)), 0, ((Nat.shiftLeft 1 28216)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28216)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 32637, 15, false, 7169⟩, ⟨(some 3), 37456, 13, false, 448⟩, ⟨(some 4), 17853, 13, true, 6405⟩, ⟨(some 5), 13647, 12, true, 6405⟩], 0x8000000000000001000002000000008000⟩,
    0⟩
]

theorem mdmlmPhaseRows4_1_checked : mdmlmPhaseRows4_1.all (fun row => row.check mdmlmPhaseLayer3) = true := by
  decide +kernel

theorem mdmlmPhaseRows4_1_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows4_1 c).Sound 4 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer3_sound mdmlmPhaseRows4_1_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
