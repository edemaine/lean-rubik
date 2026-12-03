"""Generate Lean checkpoints for the packed first-palette recurrence.

Run from the repository root with NumPy. Build the Stage modules first,
then the Step modules and finally the Checked module. The generator is
independent of the Lean checker and supplies candidate count planes.
"""

import argparse
from math import comb
from pathlib import Path

import numpy as np

from generate import network_options, permute
from moment_atlas import literal
from palette_eligibility import combine


MODULE = "Rubik.Slotnet61PackedPaletteCertificate"
NAMESPACE = "Rubik.Cube.Slotnet61.PackedCertificate"
BITS = 24
WIDTH = np.array([
    [[comb(n, a) * comb(n - a, b) if a + b <= n else 0 for b in range(5)] for a in range(5)]
    for n in range(BITS + 1)
], dtype=np.uint32)
LANES = int(WIDTH[24, 4, 4])


def rank(colors):
    """Rank the two masks in order of their physical ternary digits."""
    first_left = np.full(len(colors), 4, dtype=np.uint8)
    second_left = first_left.copy()
    lanes = np.zeros(len(colors), dtype=np.uint32)
    for wire in range(BITS - 1, -1, -1):
        marked = ((colors >> wire) & 1) != 0
        first = ((colors >> (wire + BITS)) & 1) != 0
        second = marked & ~first
        lanes += np.where(marked, WIDTH[wire, first_left, second_left], 0)
        lanes += np.where(
            second & (first_left > 0), WIDTH[wire, np.maximum(first_left, 1) - 1, second_left], 0
        )
        first_left -= first
        second_left -= second
    return lanes


def emit_stage(source, root, stage, keys, counts):
    dense = np.zeros(LANES, dtype=np.uint8)
    batch = 2**19
    for start in range(0, len(keys), batch):
        dense[rank(keys[start:start + batch])] = counts[start:start + batch]
    assert int(dense.sum()) == int(counts.sum())
    layers = int(counts.max()).bit_length()
    packet = root / f"Stage{stage:02}.bin"
    with packet.open("wb") as output:
        for digit in range(layers):
            output.write(np.packbits((dense >> digit) & 1, bitorder="little").tobytes())
    (source / f"Stage{stage:02}.lean").write_text(f"""module

public import Rubik.Slotnet61LookaheadPackedPalette
import Rubik.Slotnet61LookaheadPacket

set_option maxHeartbeats 0 in
@[expose] public def {NAMESPACE}.counts{stage:02} : List Nat :=
  {literal(packet, LANES, layers)}
""", encoding="utf-8", newline="\n")
    if stage < 24:
        (source / f"Step{stage:02}.lean").write_text(f"""module

public import {MODULE}.Stage{stage + 1:02}
public import {MODULE}.Stage{stage:02}

public section
namespace {NAMESPACE}
open Rubik.PackedPaletteWords

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem step{stage:02} :
    packedPaletteStep 24 4 4 ((adjacentSplitterBranch {stage} false).map Fin.val)
      ((adjacentSplitterBranch {stage} true).map Fin.val) counts{stage + 1:02} = counts{stage:02} := by
  decide +kernel

end {NAMESPACE}
""", encoding="utf-8", newline="\n")


def emit_assembly(source, first):
    imports = "\n".join(f"import {MODULE}.Step{stage:02}" for stage in range(first + 1, 24))
    source_code = f"""module

public import Rubik.Slotnet61LookaheadPackedSeed
public import {MODULE}.Stage{first:02}
import {MODULE}.Step{first:02}
{imports}

public section
namespace {NAMESPACE}
open Rubik.PackedPaletteWords Rubik.PackedDigits Lookahead

private theorem checked :
    packedPaletteBackward 24 4 4 packedPaletteTerminal
      (((List.finRange 24).drop {first}).map packedPaletteBranches) = counts{first:02} := by
  have h24 : packedPaletteBackward 24 4 4 packedPaletteTerminal
      (((List.finRange 24).drop 24).map packedPaletteBranches) = counts24 := by
    decide +kernel
"""
    for stage in range(23, first - 1, -1):
        source_code += f"""  have h{stage:02} : packedPaletteBackward 24 4 4 packedPaletteTerminal
      (((List.finRange 24).drop {stage}).map packedPaletteBranches) = counts{stage:02} := by
    change packedPaletteStep 24 4 4 ((adjacentSplitterBranch {stage} false).map Fin.val)
      ((adjacentSplitterBranch {stage} true).map Fin.val)
      (packedPaletteBackward 24 4 4 packedPaletteTerminal
        (((List.finRange 24).drop {stage + 1}).map packedPaletteBranches)) = _
    rw [h{stage + 1:02}, step{stage:02}]
"""
    source_code += f"""  exact h{first:02}

theorem counts_sound (word : Word 24 4 4) :
    planeCount word.rank counts{first:02} =
      continuationCount firstPaletteTerminal
        (((List.finRange 24).drop {first}).map physicalPaletteBranch)
        (word.mask true, word.mask false) := by
  rw [← checked, packedPaletteStages_sound]

end {NAMESPACE}
"""
    (source / "Checked.lean").write_text(source_code, encoding="utf-8", newline="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--first-stage", type=int, choices=range(2, 24), default=2)
    args = parser.parse_args()
    source = args.output / "Rubik" / "Slotnet61PackedPaletteCertificate"
    source.mkdir(parents=True, exist_ok=True)
    network = network_options()["split24"]
    keys = np.array([255 | (m << BITS) for m in (23, 86, 106, 149, 169, 232)], dtype=np.uint64)
    counts = np.ones(len(keys), dtype=np.uint8)
    emit_stage(source, args.output, 24, keys, counts)
    for stage in range(23, args.first_stage - 1, -1):
        left, right = (
            permute(keys, swaps[::-1] + [(a + BITS, b + BITS) for a, b in swaps[::-1]])
            for swaps in network[stage]
        )
        keys, counts = combine(left, right, counts)
        emit_stage(source, args.output, stage, keys, counts)
    emit_assembly(source, args.first_stage)


if __name__ == "__main__":
    main()
