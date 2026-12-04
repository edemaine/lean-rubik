"""Emit exact coarse label masses and prefix weights for palette eligibility.

Pass a directory produced by multiplicity.py and an output directory. Build
Tail, On, Off, and CutMetadata before the generated mass modules.
"""

import argparse
from pathlib import Path

import numpy as np

from generate import network_options, permute
from multiplicity import MODULE as MULTIPLICITY
from multiplicity import WIDTH, emit_suffix, packet, preimage


MODULE = "Rubik.Slotnet61EligibilityBaseline"
NAMESPACE = "Rubik.Cube.Slotnet61.Lookahead.EligibilityBaseline"
IMPORTS = f"""module
public import {MODULE}.Tail
public import Rubik.Slotnet61LookaheadEligibilityMass
public import {MULTIPLICITY}.Prefix
import all {MULTIPLICITY}.Prefix
import all Rubik.Slotnet61LookaheadEligibilityMass
import all Rubik.Slotnet61LookaheadFirstGoodPrefix
import Rubik.Slotnet61LookaheadPacket
"""
SECTION = f"""
public section
namespace {NAMESPACE}
open Rubik.Network Rubik.PackedDigits
open Rubik.Cube.Slotnet61.Lookahead.MultiplicityCertificate
set_option maxRecDepth 32768
set_option maxHeartbeats 0
"""


def read_planes(path):
    data = np.fromfile(path, dtype=np.uint8).reshape(-1, WIDTH // 8)
    values = np.zeros(WIDTH, dtype=np.uint8)
    for digit, bits in enumerate(data):
        values |= np.unpackbits(bits, bitorder="little") << digit
    return values


def emit(source, module, imports, body):
    (source / f"{module}.lean").write_text(
        imports + SECTION + body + f"\nend {NAMESPACE}\n", encoding="utf-8", newline="\n"
    )


def generate(multiplicity, output):
    packets = multiplicity / "packets"
    source = output / "Rubik/Slotnet61EligibilityBaseline"
    source.mkdir(parents=True, exist_ok=True)
    network = network_options()["split24"]
    active = read_planes(packets / "active-first-masks.bin") != 0
    off = read_planes(packets / "prefix-off.bin") != 0
    on = read_planes(packets / "prefix-on.bin") != 0
    total = read_planes(packets / "input-counts.bin")
    suffix = read_planes(packets / "multiplicity-3.bin")
    stage0, stage1, stage2 = network[:3]

    inputs = np.flatnonzero(active).astype(np.uint32)
    intermediate = np.where(off[inputs], permute(inputs, stage0[0]), permute(inputs, stage0[1]))
    cut = np.where(on[intermediate], permute(intermediate, stage1[1]), permute(intermediate, stage1[0]))
    weights = packet(output, "prefix-mass", np.bincount(cut, minlength=WIDTH).astype(np.uint8))

    emit_suffix(source, "Tail", 3, "tail_planes")
    for branch, (name, flag) in enumerate((("Off", "false"), ("On", "true"))):
        cut_values = preimage(suffix, stage2[branch])
        at_one = np.where(on, preimage(cut_values, stage1[1]), preimage(cut_values, stage1[0]))
        at_input = np.where(off, preimage(at_one, stage0[0]), preimage(at_one, stage0[1]))
        if branch:
            cut_on = packet(output, "cut-label-On", cut_values)
        input_values = packet(output, f"input-label-{name}", at_input)
        emit(source, name, IMPORTS, f"""
@[expose] def input{name} : List Nat := {input_values}

theorem input{name}_checked : firstGoodInputLabelPlanes {flag} = input{name} := by
  simp only [firstGoodInputLabelPlanes, cutLabelPlanes, tail_planes, firstGoodPrefixPreimage,
    onChecked, offChecked]
  decide +kernel
""")
        histogram = np.bincount(total[active], weights=at_input[active], minlength=36).astype(np.int64)
        for first in range(0, len(histogram), 6):
            declarations = "".join(f"""
theorem mass{name}{m:02} : firstGoodLabelMass {flag} {m} = {amount} := by
  unfold firstGoodLabelMass
  rw [input{name}_checked, cut_planes, inputs_checked, activeChecked]
  decide +kernel
""" for m, amount in enumerate(histogram[first:first + 6], first))
            imports = f"""module
public import {MODULE}.{name}
import {MULTIPLICITY}.Cut
import all {MULTIPLICITY}.Inputs
import all {MULTIPLICITY}.Prefix
import all Rubik.Slotnet61LookaheadEligibilityMass
"""
            emit(source, f"Mass{name}{first:02}", imports, declarations)

    emit(source, "CutMetadata", IMPORTS, f"""
@[expose] def weights : List Nat := {weights}
@[expose] def cutOn : List Nat := {cut_on}

theorem weights_checked : cutWeightPlanes = weights := by
  simp only [cutWeightPlanes, prefixInputSet, offChecked, onChecked, activeChecked]
  decide +kernel

theorem cutOn_checked : cutLabelPlanes true = cutOn := by
  rw [cutLabelPlanes, tail_planes]
  decide +kernel
""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("multiplicity", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.multiplicity, args.output)
