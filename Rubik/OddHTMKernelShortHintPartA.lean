module

public import Rubik.OddHTMKernelShortHintCheck
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def shortHint0Block0 : Nat := 0x0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shortHint0Block0_checked : checkShortHintBlock 0 0 shortHint0Block0 = true := by
  decide +kernel

def shortHint1Block0 : Nat := 0x10000100300003000000000000000008000080100001

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shortHint1Block0_checked : checkShortHintBlock 1 0 shortHint1Block0 = true := by
  decide +kernel

def shortHint2Block0 : Nat := 0x70c4000c424000240000000000000000480004806000060c0020c023008230080200802008020000200005008050bc000bc22000220000000000000000080000801000010b8020b821008210080200802008020000200005008050b4010b420004200040100401004010140101400004000b0000b01f0001f0000000000000000080000801000010ac010ac1e0041e004010040100401014010140000400

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shortHint2Block0_checked : checkShortHintBlock 2 0 shortHint2Block0 = true := by
  decide +kernel

def shortHint2Block1 : Nat := 0x680e00c0e010000100300003000000000000000064000640d0000d0a8030a80000c0000c0300c0300c03060030600c00c0c0d8000d8290002900000000000000005c0005c0b0000b0d4000d42800028000000000000000058000580a0000a0d0000d027000270000000000000000540005409000090cc000cc26000260000000000000000500005008000080c8000c8250002500000000000000004c0004c07

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shortHint2Block1_checked : checkShortHintBlock 2 128 shortHint2Block1 = true := by
  decide +kernel

def shortHint2Block2 : Nat := 0x40002a0102a010040100401004074040741101011010000100300003000000000000000070000701000010000040002a0102a01004010040100406c0406c0f0100f0a8030a80000c0000c0300c0300c0306803

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shortHint2Block2_checked : checkShortHintBlock 2 256 shortHint2Block2 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM
