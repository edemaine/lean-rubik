module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords11_44 : List CosetSolutionWord := [
  ⟨(16083, 2911, 9), 11, 0x11ab09a04440f0⟩,
  ⟨(16083, 19796, 2), 11, 0x5b048504404f0⟩,
  ⟨(16083, 19796, 3), 11, 0x5b044124404f0⟩,
  ⟨(16083, 19796, 7), 11, 0x5b04410d484f0⟩,
  ⟨(16083, 19796, 10), 11, 0x5b04853049150⟩,
  ⟨(16088, 8413, 1), 11, 0x288a2351049110⟩,
  ⟨(16088, 8413, 2), 11, 0x1c2a0c1244b530⟩,
  ⟨(16088, 8413, 3), 11, 0x1c272351043530⟩,
  ⟨(16099, 3740, 5), 11, 0x1c2d2182b825a1⟩,
  ⟨(16099, 3740, 7), 10, 0xcd21a0909204⟩,
  ⟨(16099, 24472, 0), 11, 0x19b00a1a74848d⟩,
  ⟨(16153, 31098, 1), 11, 0x604311305b541⟩,
  ⟨(16153, 31098, 2), 11, 0x6045b50d5c0e1⟩,
  ⟨(16153, 31098, 8), 11, 0x6045b52433541⟩,
  ⟨(16202, 30764, 2), 11, 0x22044356123486⟩,
  ⟨(16202, 30764, 3), 11, 0x2204434cd8120b⟩,
  ⟨(16266, 1349, 1), 11, 0x29a13060622607⟩,
  ⟨(16266, 1349, 5), 11, 0x1e045b42682207⟩,
  ⟨(16266, 1349, 6), 11, 0x1e04311a60a5aa⟩,
  ⟨(16266, 1349, 7), 11, 0x1e045b42b22607⟩,
  ⟨(16266, 1349, 8), 11, 0x1e04311ab82207⟩,
  ⟨(16266, 1349, 9), 11, 0x29a15c08b0a5aa⟩,
  ⟨(16266, 1349, 10), 11, 0x29a15c0866a1aa⟩
]

private theorem aPrefixWords11_44_checked : aPrefixWords11_44.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_44_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_44 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_44_checked c

def aPrefixWords11_45 : List CosetSolutionWord := [
  ⟨(16394, 27106, 0), 11, 0x18286a14d22887⟩,
  ⟨(16394, 27106, 1), 10, 0x1704056d21c2a⟩,
  ⟨(16394, 27106, 2), 10, 0xc14917009c87⟩,
  ⟨(16394, 27106, 3), 11, 0x18286a14d21c2a⟩,
  ⟨(16394, 27106, 4), 11, 0x182921d2d22887⟩,
  ⟨(16394, 27106, 5), 11, 0x18292182d4242a⟩,
  ⟨(16394, 27106, 6), 10, 0x1704056d22887⟩,
  ⟨(16394, 27106, 7), 11, 0x182921d2d21c2a⟩,
  ⟨(16394, 27106, 8), 10, 0xc1434d009c87⟩,
  ⟨(16394, 27106, 9), 10, 0xc1491700a82a⟩,
  ⟨(16394, 27106, 10), 11, 0x18286ac903b509⟩,
  ⟨(16394, 27106, 11), 10, 0xc1434d00a82a⟩,
  ⟨(16410, 18962, 2), 11, 0x1e0669a0b82a0a⟩,
  ⟨(16410, 18962, 3), 11, 0x29a682c2669e0a⟩,
  ⟨(16410, 18962, 6), 11, 0x1e0b0adab6a9a7⟩,
  ⟨(16410, 18962, 9), 11, 0x1e0b0988681da7⟩,
  ⟨(16410, 18962, 10), 11, 0x1e0b0adab69e0a⟩,
  ⟨(16453, 16469, 3), 11, 0x19aa234d0491a1⟩,
  ⟨(16453, 16469, 7), 11, 0x2030334f0591a1⟩,
  ⟨(16453, 16469, 9), 11, 0x19a70c161411a1⟩,
  ⟨(16489, 18858, 8), 11, 0x5a44c16444141⟩,
  ⟨(16489, 18858, 10), 11, 0x5a44116d4c141⟩,
  ⟨(16545, 26220, 3), 11, 0x41414b4c15c027⟩
]

private theorem aPrefixWords11_45_checked : aPrefixWords11_45.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_45_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_45 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_45_checked c

def aPrefixWords11_46 : List CosetSolutionWord := [
  ⟨(16584, 36029, 0), 11, 0x10cb0a48882201⟩,
  ⟨(16584, 36029, 1), 11, 0x11503288882201⟩,
  ⟨(16584, 36029, 2), 11, 0x10ed4c1013ae01⟩,
  ⟨(16584, 36029, 3), 11, 0x10ed3ada982201⟩,
  ⟨(16584, 36029, 4), 10, 0x8a825a822601⟩,
  ⟨(16584, 36029, 5), 11, 0x2a0a22da982201⟩,
  ⟨(16584, 36029, 6), 11, 0x1150404ca82201⟩,
  ⟨(16584, 36029, 7), 11, 0x10ed3ada822601⟩,
  ⟨(16584, 36029, 8), 10, 0x8a825a982201⟩,
  ⟨(16584, 36029, 9), 11, 0x11092242922601⟩,
  ⟨(16584, 36029, 10), 10, 0x876a08882201⟩,
  ⟨(16656, 9763, 2), 11, 0x34304b5446a60b⟩,
  ⟨(16656, 9763, 4), 11, 0x3430404f02220b⟩,
  ⟨(16676, 21922, 0), 11, 0x1c8d221a88248d⟩,
  ⟨(16676, 21922, 1), 11, 0x1c8d221a90a08d⟩,
  ⟨(16676, 21922, 3), 11, 0x2430306043b561⟩,
  ⟨(16676, 21922, 4), 11, 0x1da1220286a204⟩,
  ⟨(16676, 21922, 6), 11, 0x2204591a153561⟩,
  ⟨(16676, 21922, 8), 11, 0x22043408d384c1⟩,
  ⟨(16676, 21922, 11), 11, 0x1c8d224880a08d⟩,
  ⟨(16749, 14596, 1), 11, 0x29a4404d0311a7⟩,
  ⟨(16749, 14596, 2), 11, 0x1e014c0c45860a⟩,
  ⟨(16749, 14596, 3), 11, 0x1e014c16d3060a⟩,
  ⟨(16749, 14596, 4), 11, 0x29a44b4c1591a7⟩,
  ⟨(16749, 14596, 6), 11, 0x1e01410cd3060a⟩,
  ⟨(16749, 14596, 8), 11, 0x1e0141161591a7⟩,
  ⟨(16749, 36631, 4), 11, 0x40896c0e469a09⟩,
  ⟨(16749, 36631, 5), 11, 0x40866914122028⟩,
  ⟨(16749, 36631, 11), 11, 0x408b0b54d82428⟩,
  ⟨(16753, 9663, 4), 11, 0x24300b4866c088⟩,
  ⟨(16794, 3130, 0), 11, 0x19a6805412410d⟩,
  ⟨(16794, 3130, 6), 11, 0x2c262414d8112d⟩
]

private theorem aPrefixWords11_46_checked : aPrefixWords11_46.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_46_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_46 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_46_checked c

def aPrefixWords11_47 : List CosetSolutionWord := [
  ⟨(16839, 8149, 6), 11, 0x1c2b692044120b⟩,
  ⟨(16839, 8149, 11), 11, 0x28860b48d4920b⟩,
  ⟨(16839, 28781, 3), 11, 0x2a0b0ada181124⟩,
  ⟨(16985, 21925, 0), 10, 0x1b04c0c443430⟩,
  ⟨(16985, 21925, 4), 10, 0x1b0410cd4b430⟩,
  ⟨(16985, 21925, 5), 10, 0x1b04c16d4b430⟩,
  ⟨(16985, 21925, 10), 11, 0x360821d2443430⟩,
  ⟨(16985, 22020, 0), 11, 0x20905b4cb0b608⟩,
  ⟨(17028, 26305, 6), 11, 0x1209822043a487⟩,
  ⟨(17085, 20033, 1), 11, 0x40e45c101404e1⟩,
  ⟨(17085, 20033, 4), 11, 0x40e43052441141⟩,
  ⟨(17085, 20033, 6), 11, 0x41415b50441141⟩,
  ⟨(17118, 27322, 4), 11, 0x348b6910153429⟩,
  ⟨(17118, 27322, 5), 11, 0x34862410d511a8⟩,
  ⟨(17118, 27322, 10), 11, 0x3486241243b429⟩,
  ⟨(17118, 27324, 0), 11, 0x5100993030606⟩,
  ⟨(17118, 27324, 1), 11, 0x4eb2360850606⟩,
  ⟨(17118, 27324, 2), 10, 0x288048748606⟩,
  ⟨(17118, 27324, 3), 10, 0x28804885342b⟩,
  ⟨(17118, 27324, 4), 11, 0x510325b030606⟩,
  ⟨(17118, 27324, 5), 9, 0x1485b030606⟩,
  ⟨(17118, 27324, 6), 11, 0x4eb236062350a⟩,
  ⟨(17118, 27324, 7), 10, 0x290b6074b42b⟩,
  ⟨(17118, 27324, 8), 10, 0x26534243342b⟩,
  ⟨(17118, 27324, 9), 10, 0x265342458606⟩,
  ⟨(17118, 27324, 10), 11, 0x5100916442c2b⟩,
  ⟨(17118, 27324, 11), 10, 0x2880486810e9⟩,
  ⟨(17214, 38117, 8), 11, 0x1da15b6044b4c1⟩,
  ⟨(17220, 16689, 4), 10, 0x1044c0cd490d0⟩,
  ⟨(17229, 7576, 3), 11, 0x28896aa0469a06⟩,
  ⟨(17229, 7576, 4), 11, 0x1c282283022e06⟩,
  ⟨(17229, 7576, 11), 11, 0x1c2981e0469a06⟩
]

private theorem aPrefixWords11_47_checked : aPrefixWords11_47.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_47_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_47 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_47_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
