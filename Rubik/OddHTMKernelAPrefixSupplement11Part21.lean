module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords11_84 : List CosetSolutionWord := [
  ⟨(27309, 30338, 0), 11, 0x2da12188709da8⟩,
  ⟨(27309, 30338, 2), 11, 0x188d3b4f0591a8⟩,
  ⟨(27309, 30338, 3), 11, 0x188d3b54d33429⟩,
  ⟨(27309, 30338, 4), 11, 0x21416c16182826⟩,
  ⟨(27309, 30338, 7), 11, 0x188d81a04540e9⟩,
  ⟨(27309, 30338, 8), 11, 0x188d540ed33429⟩,
  ⟨(27309, 30338, 11), 11, 0x188d82c8d425ab⟩,
  ⟨(27330, 32289, 11), 11, 0x49041130219a7⟩,
  ⟨(27398, 3059, 6), 11, 0x282b0b4900ac28⟩,
  ⟨(27435, 28238, 11), 11, 0x2c280b54481130⟩,
  ⟨(27437, 13511, 0), 11, 0x10ed329a882604⟩,
  ⟨(27437, 13511, 1), 11, 0x11503ac2982604⟩,
  ⟨(27437, 13511, 2), 11, 0x10ed329a90a204⟩,
  ⟨(27437, 13511, 3), 11, 0x10ed3ac880a204⟩,
  ⟨(27437, 13511, 4), 11, 0x10cb0a0880a204⟩,
  ⟨(27437, 13511, 5), 11, 0x2a0a22c880a204⟩,
  ⟨(27437, 13511, 6), 11, 0x1150490eb82604⟩,
  ⟨(27437, 13511, 7), 11, 0x10ed4412432a04⟩,
  ⟨(27437, 13511, 8), 10, 0x8a824880a204⟩,
  ⟨(27437, 13511, 9), 10, 0x8a821a90a204⟩,
  ⟨(27437, 13511, 10), 10, 0x876a42982604⟩,
  ⟨(27437, 13511, 11), 10, 0x8a821a882604⟩
]

private theorem aPrefixWords11_84_checked : aPrefixWords11_84.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_84_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_84 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_84_checked c

def aPrefixWords11_85 : List CosetSolutionWord := [
  ⟨(27532, 16340, 1), 11, 0x34f05348b82426⟩,
  ⟨(27532, 16340, 2), 11, 0x34f03c02b6a1ab⟩,
  ⟨(27532, 16340, 3), 11, 0x34f0534860a5ab⟩,
  ⟨(27532, 16340, 4), 11, 0x34f0534860a026⟩,
  ⟨(27532, 16340, 6), 11, 0x354d3b48b82426⟩,
  ⟨(27532, 16340, 7), 11, 0x354d5402b6a1ab⟩,
  ⟨(27532, 16340, 9), 11, 0x354d3b4860a026⟩,
  ⟨(27532, 16340, 11), 11, 0x354d3b4860a5ab⟩,
  ⟨(27532, 31570, 8), 11, 0x40270adab81a07⟩,
  ⟨(27532, 31570, 11), 11, 0x40270988b0ae07⟩,
  ⟨(27532, 34524, 0), 11, 0x402722c8609a0a⟩,
  ⟨(27532, 34524, 3), 11, 0x402721a066ae0a⟩,
  ⟨(27575, 9565, 0), 11, 0x342d3353039208⟩,
  ⟨(27575, 9565, 4), 11, 0x342d585243b489⟩,
  ⟨(27575, 9565, 8), 11, 0x342d335043b489⟩,
  ⟨(27575, 9565, 9), 11, 0x342d5850d51208⟩,
  ⟨(27578, 20472, 1), 11, 0x1e043050d225a7⟩,
  ⟨(27578, 20472, 5), 11, 0x29a15b504821a7⟩,
  ⟨(27578, 20472, 6), 11, 0x29a1311100a60a⟩,
  ⟨(27578, 20472, 7), 11, 0x29a1311216a20a⟩,
  ⟨(27578, 20472, 9), 11, 0x1e0430524821a7⟩,
  ⟨(27578, 20472, 10), 11, 0x1e045c1016a20a⟩,
  ⟨(27578, 20472, 11), 11, 0x1e045c12d225a7⟩,
  ⟨(27578, 21168, 1), 11, 0x41415b5212356d⟩
]

private theorem aPrefixWords11_85_checked : aPrefixWords11_85.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_85_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_85 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_85_checked c

def aPrefixWords11_86 : List CosetSolutionWord := [
  ⟨(27636, 9228, 0), 11, 0x3427224880a1aa⟩,
  ⟨(27636, 9228, 1), 11, 0x342a0a20922207⟩,
  ⟨(27636, 9228, 3), 11, 0x3427221a8825aa⟩,
  ⟨(27636, 15932, 2), 11, 0x34f03c02981a09⟩,
  ⟨(27636, 15932, 3), 11, 0x354d3b4880ae09⟩,
  ⟨(27636, 15932, 4), 11, 0x34f05348809828⟩,
  ⟨(27636, 15932, 5), 11, 0x34f0534896ac28⟩,
  ⟨(27636, 15932, 7), 11, 0x354d5402981a09⟩,
  ⟨(27636, 15932, 9), 11, 0x354d3b48809828⟩,
  ⟨(27636, 15932, 10), 11, 0x354d3b4896ac28⟩,
  ⟨(27636, 15932, 11), 11, 0x34f0534880ae09⟩,
  ⟨(27636, 18826, 5), 11, 0x342a225a82260a⟩,
  ⟨(27636, 18826, 6), 11, 0x34270a6080a5a7⟩,
  ⟨(27636, 18826, 8), 11, 0x34270a6096a1a7⟩,
  ⟨(27636, 18826, 9), 11, 0x34270a0888220a⟩,
  ⟨(27636, 18826, 11), 11, 0x34270a0890a5a7⟩,
  ⟨(27676, 1994, 0), 11, 0x1d648248981201⟩,
  ⟨(27676, 1994, 8), 11, 0x242d3ac8981201⟩,
  ⟨(27676, 27106, 10), 11, 0x2a04805645c16d⟩,
  ⟨(27681, 35577, 4), 11, 0x34304054d0a1ab⟩,
  ⟨(27681, 35577, 9), 11, 0x34304b4e1825ab⟩,
  ⟨(27681, 35577, 11), 11, 0x3430404f022426⟩
]

private theorem aPrefixWords11_86_checked : aPrefixWords11_86.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_86_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_86 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_86_checked c

def aPrefixWords11_87 : List CosetSolutionWord := [
  ⟨(27714, 22911, 3), 11, 0x4026504f022428⟩,
  ⟨(27714, 24918, 0), 11, 0x182b218305c08b⟩,
  ⟨(27714, 24918, 1), 11, 0x2e0b69a043408b⟩,
  ⟨(27714, 24918, 4), 11, 0x2e0b6ac8d311a6⟩,
  ⟨(27714, 24918, 5), 11, 0x182682c305c08b⟩,
  ⟨(27714, 24918, 7), 11, 0x2e06218305c08b⟩,
  ⟨(27714, 24918, 10), 11, 0x182b22e043408b⟩,
  ⟨(27714, 24918, 11), 11, 0x182b22e04591a6⟩,
  ⟨(27714, 29291, 0), 11, 0x501692043a5a9⟩,
  ⟨(27714, 29291, 1), 11, 0x50169204304ca⟩,
  ⟨(27714, 29291, 6), 11, 0x5016920442888⟩,
  ⟨(27714, 29291, 11), 11, 0x4ca0b43022da9⟩,
  ⟨(27714, 39869, 0), 11, 0x3486240e96c028⟩,
  ⟨(27714, 39869, 1), 11, 0x348b690cd810ca⟩,
  ⟨(27714, 39869, 3), 11, 0x34862416d810ca⟩,
  ⟨(27714, 39869, 4), 10, 0x1a43120609209⟩,
  ⟨(27714, 39869, 11), 11, 0x34874c02b09209⟩,
  ⟨(27810, 13799, 11), 11, 0x48d4910d22e0a⟩,
  ⟨(27854, 9539, 10), 11, 0x1204411a8091ab⟩,
  ⟨(27890, 7887, 3), 11, 0x342621e013a426⟩,
  ⟨(27890, 9509, 3), 11, 0x4086506096c026⟩,
  ⟨(27890, 9509, 5), 11, 0x4089810ca6c026⟩,
  ⟨(27890, 9509, 6), 11, 0x40875b4286c026⟩,
  ⟨(27890, 9509, 11), 11, 0x40875b429091ab⟩,
  ⟨(27890, 33203, 5), 11, 0x4c1811a432886⟩,
  ⟨(27890, 33203, 6), 11, 0x50a0c02d22086⟩,
  ⟨(27890, 33203, 11), 11, 0x4c1811a44b4e9⟩,
  ⟨(27890, 37974, 0), 11, 0x20292202d4b489⟩,
  ⟨(27890, 37974, 2), 11, 0x25a82202d4b489⟩,
  ⟨(27890, 37974, 6), 11, 0x20286a42d4b489⟩,
  ⟨(27890, 37974, 9), 11, 0x25a98249041208⟩,
  ⟨(27890, 37974, 10), 11, 0x25a9821a443489⟩
]

private theorem aPrefixWords11_87_checked : aPrefixWords11_87.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_87_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_87 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_87_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
