"""Generate Lean checks of the coarse splitter's multiplicity histogram.

Run from the repository root with NumPy. The generated modules check
packed predecessor counts at each splitter stage, the two fixed prefix
decisions, and the resulting histogram.

Compile the stage modules and Prefix first, then Cut and Inputs, then
Histogram and Maximum.
"""

import argparse
from itertools import combinations
from pathlib import Path

import numpy as np

from generate import network_options, permute
from moment_atlas import literal


WIDTH = 2**24
MODULE = "Rubik.Slotnet61MultiplicityCertificate"
NAMESPACE = "Rubik.Cube.Slotnet61.Lookahead.MultiplicityCertificate"
IMPORTS = """module

public import Rubik.Slotnet61LookaheadMultiplicity
import all Rubik.Slotnet61LookaheadMultiplicity
import all Rubik.Slotnet61LookaheadFirstGoodPrefix
import Rubik.Slotnet61LookaheadPacket
"""
OPTIONS = """
open Rubik.Cube.Slotnet61 Rubik.Cube.Slotnet61.Lookahead
open Rubik.PackedDigits Rubik.Network

set_option maxRecDepth 32768
set_option maxHeartbeats 0
"""


def emit(source, name, text, extra_imports=""):
    path = source / f"{name}.lean"
    path.write_text(IMPORTS + extra_imports + OPTIONS + text, encoding="utf-8", newline="\n")


def packet(directory, name, values):
    layers = max(1, int(values.max()).bit_length())
    path = directory / f"{name}.bin"
    with path.open("wb") as output:
        for digit in range(layers):
            output.write(np.packbits((values >> digit) & 1, bitorder="little").tobytes())
    return literal(path, len(values), layers)


def stages(source, packets, network):
    values = np.zeros(WIDTH, dtype=np.uint8)
    values[255] = 1
    before = packet(packets, "multiplicity-24", values)
    for stage in range(23, 1, -1):
        masks = np.flatnonzero(values)
        counts = np.zeros_like(values)
        for swaps in network[stage]:
            counts[permute(masks, swaps[::-1])] += values[masks]
        values = counts
        after = packet(packets, f"multiplicity-{stage}", values)
        name = f"Stage{stage:02}"
        emit(source, name, f"""
namespace {NAMESPACE}.{name}

@[expose] public def before : List Nat := {before}
@[expose] public def after : List Nat := {after}

public theorem step_checked :
    routeCountStep (split24[{stage}]'(by decide)) before = after := by
  decide +kernel

end {NAMESPACE}.{name}
""")
        before = after
    return values


def preimage(values, swaps):
    nonzero = np.flatnonzero(values)
    result = np.zeros_like(values)
    result[permute(nonzero, swaps[::-1])] = values[nonzero]
    return result


def prefix(source, packets, network, counts):
    reachable = (counts != 0).astype(np.uint8)
    stage1_off, stage1_on = network[1]
    stage0_off, stage0_on = network[0]
    on = preimage(reachable, stage1_on)
    off = preimage(on | preimage(reachable, stage1_off), stage0_off)
    one = np.where(on, preimage(counts, stage1_on), preimage(counts, stage1_off))
    inputs = np.where(off, preimage(one, stage0_off), preimage(one, stage0_on))
    active = np.zeros(WIDTH, dtype=np.uint8)
    for wires in combinations(range(24), 8):
        active[sum(1 << wire for wire in wires)] = 1
    declarations = "".join(
        f"@[expose] public def {definition} : List Nat := {packet(packets, name, data)}\n"
        for definition, name, data in (
            ("off", "prefix-off", off), ("on", "prefix-on", on),
            ("inputCounts", "input-counts", inputs), ("activeMasks", "active-first-masks", active),
        )
    )
    emit(source, "Prefix", f"""
{declarations}
private theorem offChecked : preferOffFirst = off.head! := by decide +kernel
private theorem onChecked : preferOnSecond = on.head! := by decide +kernel
private theorem activeChecked : weightBitmap 24 8 = activeMasks.head! := by decide +kernel
""")
    return np.bincount(inputs[active != 0], minlength=36).tolist()


def emit_suffix(source, name, first, theorem):
    shifts = "".join(f"import {MODULE}.Stage{stage:02}\n" for stage in range(first + 1, 24))
    text = f"""
open {NAMESPACE}

public theorem {theorem} :
    routeCountPlanes 255#24 (split24.drop {first}) = Stage{first:02}.after := by
  have terminal : routeCountPlanes 255#24 (split24.drop 24) = Stage23.before := by decide +kernel
"""
    for stage in range(23, first - 1, -1):
        previous = "terminal" if stage == 23 else f"h{stage + 1:02}"
        text += f"""  have h{stage:02} : routeCountPlanes 255#24 (split24.drop {stage}) = Stage{stage:02}.after := by
    change routeCountStep (split24[{stage}]'(by decide))
      (routeCountPlanes 255#24 (split24.drop {stage + 1})) = Stage{stage:02}.after
    rw [{previous}]
    exact Stage{stage:02}.step_checked
"""
    emit(source, name, text + f"  exact h{first:02}\n", f"public import {MODULE}.Stage{first:02}\n" + shifts)


def assemble(source, histogram):
    emit_suffix(source, "Cut", 2, "cut_planes")
    emit(source, "Inputs", f"""
open {NAMESPACE}

private theorem inputs_checked : Stage02.after.map firstGoodPrefixPreimage = inputCounts := by
  unfold firstGoodPrefixPreimage
  simp only [onChecked, offChecked]
  decide +kernel
""", f"import {MODULE}.Stage02\nimport all {MODULE}.Prefix\n")
    emit(source, "Histogram", f"""
@[expose] public def routeHistogram : List Nat := {histogram}

public theorem first_good_route_histogram : firstGoodMultiplicityHistogram 36 = routeHistogram := by
  simp only [firstGoodMultiplicityHistogram, forcePlanes_eq, forceNat_eq,
    cut_planes, inputs_checked, activeChecked]
  decide +kernel

public theorem first_good_route_bin {{n : Nat}} (hn : n < 36) :
    Nat.card {{x : BitVec 24 // x.cpop.toNat = 8 ∧
      routeMultiplicityCount 255#24 (split24.drop 2) (firstGoodAfterPrefix x) = n}} =
      routeHistogram[n]?.getD 0 := by
  rw [← firstGoodMultiplicityHistogram_sound hn, first_good_route_histogram]

#print axioms first_good_route_bin
""", f"import {MODULE}.Cut\nimport all {MODULE}.Inputs\nimport all {MODULE}.Prefix\n")
    emit(source, "Maximum", f"""
open {NAMESPACE}

private def allLanes : Nat := 2 ^ (2 ^ 24) - 1

private theorem noLargeCount :
    (List.range 28).all (fun i => selectCount Stage02.after (36 + i) allLanes == 0) = true := by
  decide +kernel

public theorem first_splitter_suffix_multiplicity_le (x : BitVec 24) :
    routeMultiplicityCount 255#24 (split24.drop 2) x ≤ 35 := by
  rw [← routeCountPlanes_sound, cut_planes]
  let k := planeCount x.toNat Stage02.after
  have hlt : k < 64 := by
    have h := planeCount_lt_pow_length x.toNat Stage02.after
    have hn : Stage02.after.length = 6 := rfl
    rwa [hn] at h
  by_contra! h
  have he : 36 + (k - 36) = k := by omega
  have hz := beq_iff_eq.mp (List.all_eq_true.mp noLargeCount (k - 36)
    (List.mem_range.mpr (by omega)))
  rw [he] at hz
  have ht : allLanes.testBit x.toNat = true := by
    simp only [allLanes, Nat.testBit_two_pow_sub_one, decide_eq_true x.isLt]
  have hf := congrArg (fun bitmap : Nat => bitmap.testBit x.toNat) hz
  simp only [selectCount_testBit, ht, k, decide_true, Bool.and_true, Nat.zero_testBit] at hf
  cases hf

#print axioms first_splitter_suffix_multiplicity_le
""", f"public import {MODULE}.Cut\nimport Mathlib.Tactic\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    root = parser.parse_args().output
    packets = root / "packets"
    source = root / "lean" / "Rubik" / "Slotnet61MultiplicityCertificate"
    packets.mkdir(parents=True, exist_ok=True)
    source.mkdir(parents=True, exist_ok=True)
    network = network_options()["split24"]
    counts = stages(source, packets, network)
    assemble(source, prefix(source, packets, network, counts))


if __name__ == "__main__":
    main()
