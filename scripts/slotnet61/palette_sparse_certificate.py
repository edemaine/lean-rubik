"""Emit Lean checks for the sparse first-finisher recurrence.

Run from the repository root with NumPy. Compile the emitted modules in
descending stage order, starting at Stage24.
"""

import argparse
from pathlib import Path

import numpy as np

from generate import network_options, permute
from palette_eligibility import combine


MODULE = "Rubik.Slotnet61PaletteCertificate"
NAMESPACE = "Rubik.Cube.Slotnet61.Lookahead.PaletteCertificate"


def emit_stage(folder, stage, keys, counts):
    header = """module

public import Rubik.Slotnet61LookaheadSparseCertificate
"""
    if stage < 24:
        header += f"public import {MODULE}.Stage{stage + 1:02}\n"
    header += f"""
public section
namespace {NAMESPACE}

set_option maxRecDepth 131072
set_option maxHeartbeats 0

@[expose] def stage{stage:02}Rows : List (Nat × Nat) := [
"""
    if stage == 24:
        proof = """
theorem stage24_checked : paletteSparseBackward (split24.drop 24) = stage24Rows := by
  decide +kernel
"""
    else:
        proof = f"""
private theorem step :
    paletteSparseStep (split24[{stage}]'(by decide)) stage{stage + 1:02}Rows = stage{stage:02}Rows := by
  decide +kernel

theorem stage{stage:02}_checked : paletteSparseBackward (split24.drop {stage}) = stage{stage:02}Rows := by
  change paletteSparseStep (split24[{stage}]'(by decide))
    (paletteSparseBackward (split24.drop {stage + 1})) = stage{stage:02}Rows
  rw [stage{stage + 1:02}_checked, step]
"""
    with (folder / f"Stage{stage:02}.lean").open("w", encoding="utf-8", newline="\n") as output:
        output.write(header)
        for begin in range(0, len(keys), 8):
            if begin:
                output.write(",\n")
            output.write("  " + ", ".join(
                f"({key}, {count})" for key, count in zip(
                    keys[begin:begin + 8], counts[begin:begin + 8], strict=True
                )
            ))
        output.write("\n]\n" + proof + f"\nend {NAMESPACE}\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--first-stage", type=int, choices=range(2, 25), default=14)
    args = parser.parse_args()
    folder = args.output / "Rubik" / "Slotnet61PaletteCertificate"
    folder.mkdir(parents=True, exist_ok=True)
    network = network_options()["split24"]
    keys = np.array([255 + (n << 24) for n in (23, 86, 106, 149, 169, 232)], dtype=np.uint64)
    counts = np.ones(len(keys), dtype=np.uint8)
    emit_stage(folder, 24, keys, counts)
    for stage in range(23, args.first_stage - 1, -1):
        left, right = (
            permute(keys, swaps[::-1] + [(a + 24, b + 24) for a, b in swaps[::-1]])
            for swaps in network[stage]
        )
        keys, counts = combine(left, right, counts)
        emit_stage(folder, stage, keys, counts)


if __name__ == "__main__":
    main()
