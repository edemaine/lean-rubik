"""Generate the suffix atlas used by the weighted lookahead bound.

Run from the repository root with NumPy. The resulting Lean files check
the sorting effect and histogram of the generated routing words.
"""

import argparse
import json
from pathlib import Path

import numpy as np

from generate import INF, PALETTE, Evaluator, best_routes, finisher_table, group_out, network_options, write_block


STAGES = (0, 1, 2, 3, 4, 5, 16, 23)
PRICES = (59135, 43286, 22908, -29517, 5188, -12560, 50515, 52292)
NAMESPACE = "Rubik.Cube.Slotnet61.Lookahead.MomentAtlas"
MODULE = "Rubik.Slotnet61MomentAtlas"
FLAGS = ("fun i => i < 2", "fun i => i == 0", "fun i => i == 2")


def choices():
    network = network_options()
    splitter = network["refinedSplit16"]
    evaluator = Evaluator(16, 8, splitter)
    costs, routes, images = best_routes(evaluator, splitter, [0] * len(splitter), 16, 128, True)
    limit = int((costs < INF).sum(axis=1).max())
    assert limit < costs.shape[1]
    routes = np.stack(routes[:limit], axis=1)
    picks = (PALETTE[None, :] >> np.arange(8, dtype=np.uint16)[:, None]) & 1
    tails = []
    for group, name in enumerate(("finishSecond", "finishThird")):
        _, finisher = finisher_table(network[name], [1] + [0] * 6)
        start = 8 * group
        tails.append(np.stack([
            finisher[group_out(image[:, start:start + 8] - start, picks)] for image in images[:limit]
        ], axis=1))
    splitter_cost = sum(price * ((routes.astype(np.int32) >> stage) & 1)
                        for stage, price in zip(STAGES[:6], PRICES[:6], strict=True))
    splitter_cost = np.where(costs[:, :limit] < INF, splitter_cost, INF)
    left, right = tails
    left_cost = PRICES[6] * (left.astype(np.int32) & 1)
    right_cost = PRICES[7] * (right.astype(np.int32) & 1)
    rows = np.arange(evaluator.population)[:, None]
    for palette in range(len(PALETTE)):
        selected = (splitter_cost[:, :, None] + left_cost[:, :, palette, None] + right_cost).argmin(axis=1)
        words = routes[rows, selected] | (left[rows, selected, palette].astype(np.uint32) << 16)
        words |= right[rows, selected, np.arange(len(PALETTE))].astype(np.uint32) << 23
        yield words.T


def literal(path, width, layers):
    return f"choice_packet% {json.dumps(path.as_posix())} {width} {layers}"


def write_histogram(path, values):
    layers = int(values.max()).bit_length()
    bits = (values[None, :] >> np.arange(layers, dtype=np.uint64)[:, None]) & 1
    np.packbits(bits, axis=1, bitorder="little").tofile(path)
    return literal(path, len(values), layers)


def emit_packet(index, words, packets, source):
    name = f"Packet{index:02}"
    data = packets / f"16-{index:02}.bin"
    write_block(data, words.reshape(-1), 30)
    sorting = "\n\n".join(f"""private theorem plane{i} :
    runPacked secondPacketSize secondPacketStages acts (secondInitial {index} ({flag})) =
      targetPlanes secondPacketSize (({flag}) ∘ secondPacketTarget) := by
  decide +kernel""" for i, flag in enumerate(FLAGS))
    text = f"""module

public import Rubik.Slotnet61LookaheadPacket
public import Rubik.PackedPlaneCounts
meta import Rubik.Slotnet61LookaheadPacket

@[expose] public section

namespace {NAMESPACE}.{name}

set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def acts : List Nat := {literal(data, words.size, 30)}

{sorting}

theorem valid : secondPacketCheck {index} acts = true := by
  exact secondPacketCheck_intro (j := {index}) (acts := acts) rfl plane0 plane1 plane2
"""
    counts = []
    for stage in STAGES:
        count = ((words >> stage) & 1).sum(axis=0)
        counts.append(count)
        histogram = write_histogram(packets / f"counts-{index:02}-{stage:02}.bin", count)
        text += f"""
def histogram{stage} : List Nat := {histogram}

theorem histogram{stage}CountChecked :
    PackedDigits.countBlocks 12870 70 (acts[{stage}]?.getD 0) = histogram{stage} := by
  decide +kernel
"""
    (source / f"{name}.lean").write_text(text + f"\nend {NAMESPACE}.{name}\n", encoding="utf-8")
    return np.stack(counts)


def emit_assembly(total, packets, source):
    names = [f"Packet{i:02}" for i in range(len(PALETTE))]
    imports = "\n".join(f"public import {MODULE}.{name}" for name in names)

    def dispatch(definition, field, noncomputable=False):
        alternatives = "\n".join(f"  | {i} => {name}.{field}" for i, name in enumerate(names))
        modifier = "noncomputable " if noncomputable else ""
        return f"""{modifier}def {definition} (j : Fin paletteSize) : List Nat :=
  match j.val with
{alternatives}
  | _ => []

"""

    text = f"""module

public import Rubik.Slotnet61LookaheadMomentPolicy
{imports}
meta import Rubik.Slotnet61LookaheadPacket
import Mathlib.Tactic

open Rubik.PackedDigits

@[expose] public section
namespace {NAMESPACE}

set_option maxRecDepth 32768
set_option maxHeartbeats 0

"""
    text += dispatch("atlasChoices", "acts", noncomputable=True)
    text += """theorem atlasValid (j : Fin paletteSize) : secondPacketCheck j.val (atlasChoices j) = true := by
  fin_cases j
"""
    text += "".join(f"  · exact {name}.valid\n" for name in names)
    for stage, values in zip(STAGES, total, strict=True):
        blocks = f"atlasBlocks{stage}"
        histogram = f"fullHistogram{stage}"
        text += "\n" + dispatch(blocks, f"histogram{stage}")
        text += f"""theorem blocksChecked{stage} (j : Fin paletteSize) :
    countBlocks coarseSecondSize paletteSize ((atlasChoices j)[{stage}]?.getD 0) = {blocks} j := by
  fin_cases j
"""
        text += "".join(f"  · exact {name}.histogram{stage}CountChecked\n" for name in names)
        count = write_histogram(packets / f"full-count-{stage}.bin", values)
        text += f"""
def {histogram} : List Nat := {count}

theorem histogramChecked{stage} :
    sumPlaneCounts (List.ofFn {blocks}) = {histogram} := by
  decide +kernel

theorem tailCountChecked{stage} (p : JointTable) (h : p.second = atlasChoices) (x : CoarseTail) :
    p.tailCount {stage} false x = planeCount x.val {histogram} := by
  rw [← planeCount_tail, h]
  have hs : List.ofFn (fun j : Fin paletteSize =>
      countBlocks coarseSecondSize paletteSize ((atlasChoices j)[{stage}]?.getD 0)) =
      List.ofFn {blocks} := congrArg List.ofFn (funext blocksChecked{stage})
  rw [hs, histogramChecked{stage}]

"""
    (source / "All.lean").write_text(text + f"end {NAMESPACE}\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    root = parser.parse_args().output
    packets = root / "packets"
    source = root / "lean" / "Rubik" / "Slotnet61MomentAtlas"
    packets.mkdir(parents=True, exist_ok=True)
    source.mkdir(parents=True, exist_ok=True)
    total = np.zeros((len(STAGES), 12870), dtype=np.uint64)
    for index, words in enumerate(choices()):
        total += emit_packet(index, words, packets, source)
    emit_assembly(total, packets, source)


if __name__ == "__main__":
    main()
