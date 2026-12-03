"""Count the two-finalist policy with exact integers in an independent C++ implementation.

Run from the repository root with NumPy and a C++20 compiler with OpenMP.
The output provides candidate rates and a kernel-checkable tail packet.
With --first-overlap, seven splitter counts are upper bounded using only
the first finisher overlap. With --constant-overlap, both nominations
come from the same overlap class for every tail mask of a given cut state.
"""

import argparse
import json
from math import log2
import os
from pathlib import Path
import subprocess

import numpy as np

from generate import Evaluator, PALETTE, best_routes, finisher_table, network_options, permute


TRACKED = (0, 1, 2, 24, 31, 32, 33, 34, 35, 36, 47, 54)
# Offset zero is free at each splitter. Scores use only these seven branch prices.
SPLIT_WEIGHTS = {2: 9890, 31: 41965, 32: 34466, 33: 7900, 34: -19703, 35: 3579, 36: -5124}


def wire_destinations(swaps):
    wires = np.arange(24, dtype=np.uint8)
    for a, b in swaps:
        wires = np.where(wires == a, b, np.where(wires == b, a, wires))
    return wires


def splitter_suffix(network):
    """Group all last-22-stage words by the mask from which they sort."""
    masks = np.array([255], dtype=np.uint32)
    words = np.array([0], dtype=np.uint32)
    images = np.arange(24, dtype=np.uint8).reshape(1, -1)
    for stage in range(23, 1, -1):
        off, on = network[stage]
        masks = np.concatenate((permute(masks, off[::-1]), permute(masks, on[::-1])))
        words = np.concatenate((words, words | (1 << stage)))
        images = np.concatenate((images[:, wire_destinations(off)], images[:, wire_destinations(on)]))
    order = np.lexsort((words, masks))
    masks, words, images = masks[order], words[order], images[order]
    selected = (masks[:, None] >> np.arange(24, dtype=np.uint32)) & 1
    positions = np.take_along_axis(images, np.argsort(1 - selected, axis=1, kind="stable"), axis=1)
    assert np.all(np.sort(positions[:, :8], axis=1) == np.arange(8))
    cuts, counts = np.unique(masks, return_counts=True)
    return cuts, counts, words, positions


def write_tail_certificate(work, words):
    packet = work / "tail-choices.bin"
    with packet.open("wb") as output:
        for stage in range(16):
            output.write(np.packbits((words >> stage) & 1, bitorder="little").tobytes())
    name = json.dumps(packet.resolve().as_posix(), ensure_ascii=False)
    count_proofs = []
    for stage in (31, 32, 33, 34, 36):
        offset = stage - 31
        complement = stage in (34, 36)
        count = int(np.count_nonzero(((words >> offset) & 1) != complement))
        count_proofs.append(f"""theorem tail_count_{stage} :
    (Finset.univ.filter fun j : Fin coarseSecondSize =>
      (firstGoodTailRoute tail_checked j).word[{offset}]?.getD false ^^ {str(complement).lower()}).card =
      {count} := by
  simp only [firstGoodTailRoute, laneWord_bit]
  rw [← packetBranchCount_eq (by decide)]
  decide +kernel

#print axioms tail_count_{stage}
""")
    (work / "TailChecked.lean").write_text(
        f"""module

import all Rubik.Slotnet61LookaheadFirstGoodCensus
import Rubik.Slotnet61LookaheadTable

open Rubik.Cube.Slotnet61.Lookahead

private def tailActs : List Nat := choice_packet% {name} 12870 16

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem tail_checked : firstGoodTailCheck tailActs = true := by
  decide +kernel

#print axioms tail_checked

{chr(10).join(count_proofs)}
""",
        encoding="utf-8",
        newline="\n",
    )


def write_geometry(path):
    networks = network_options()
    first = Evaluator(24, 8, networks["split24"])
    cuts, counts, words, positions = splitter_suffix(networks["split24"])
    assert len(cuts) == first.transitions[1][1]
    states = np.arange(first.population)
    early_counts = []
    for stage in range(2):
        (off, on), size = first.transitions[stage]
        choose_on = off[states] == size if stage == 0 else on[states] < size
        states = np.where(choose_on, on[states], off[states])
        early_counts.append(int(choose_on.sum()))
    mass = np.bincount(states, minlength=len(cuts))
    assert len(mass) == len(cuts) and min(mass) > 0 and max(mass) < 65536

    def excluded(name, prefer_on):
        _, words = finisher_table(networks[name], [-1 if prefer_on else 1] + [0] * 6)
        bad = PALETTE[(words[PALETTE] & 1) != prefer_on]
        assert len(bad) == 6
        return bad

    first_bad = excluded("finishFirst", True)
    second_bad = [excluded("finishSecond", False), excluded("finishThird", False)]
    tail_network = networks["refinedSplit16"]
    second = Evaluator(16, 8, tail_network)
    weights = [SPLIT_WEIGHTS.get(i, 0) for i in range(61)]
    _, tail_words, images = best_routes(second, tail_network, weights[31:47], 16, 1, True)
    tail = np.zeros((65536, 13), dtype="<u2")
    y = second.initial
    tail[y, 0] = tail_words[0]
    write_tail_certificate(path.parent, tail_words[0])
    grouped = np.argsort(1 - ((y[:, None] >> np.arange(16, dtype=np.uint32)) & 1),
                         axis=1, kind="stable")
    for group, bad in enumerate(second_bad):
        lane = slice(8 * group, 8 * (group + 1))
        for j, mask in enumerate(bad):
            pullback = (mask >> (images[0][:, lane] - 8 * group)) & 1
            tail[y, 1 + 6 * group + j] = np.sum(pullback << grouped[:, lane], axis=1)

    routes = np.empty((len(words), 28), dtype=np.uint8)
    routes[:, :4] = words.astype("<u4").view(np.uint8).reshape(-1, 4)
    routes[:, 4:] = positions
    with path.open("wb") as output:
        for values, kind in [
            ([len(counts), len(words)], "<u4"),
            (weights, "<i4"),
            (first_bad, "<u2"),
            (mass, "<u2"),
            (counts, "<u2"),
        ]:
            np.asarray(values, dtype=kind).tofile(output)
        routes.tofile(output)
        tail.tofile(output)
    return first.population, early_counts, cuts


def write_overlap_class_certificate(work, cuts, tags, masses):
    assert len(cuts) == len(tags) and np.all(tags < 4)
    path = work / "overlap-classes-positive.bin"
    with path.open("wb") as output:
        for tag in (1, 2, 3):
            bitmap = np.zeros(1 << 24, dtype=np.uint8)
            bitmap[cuts[tags == tag]] = 1
            output.write(np.packbits(bitmap, bitorder="little").tobytes())
    name = json.dumps(path.resolve().as_posix(), ensure_ascii=False)
    rows = ", ".join(map(str, masses[1:]))
    source = f'''module
import all Rubik.Slotnet61LookaheadFirstGoodPrefix
import Rubik.Slotnet61LookaheadPacket
import Mathlib.Tactic

open Rubik.Cube.Slotnet61.Lookahead

private def classes : List Nat := choice_packet% {name} 16777216 3
private def mass (tag : Fin 3) : Nat := ![{rows}] tag

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem classMass_checked (tag : Fin 3) :
    countPow 24 (singletonInput (classes[tag.val]?.getD 0)) = mass tag := by
  fin_cases tag <;> decide +kernel

private theorem classMass_exact (tag : Fin 3) :
    Nat.card {{x : BitVec 24 // x.cpop.toNat = 8 ∧
      (classes[tag.val]?.getD 0).testBit (firstGoodAfterPrefix x).toNat = true}} = mass tag :=
  count_singleton_input _ _ _ (fun _ => Iff.rfl) (classMass_checked tag)

#print axioms classMass_exact
'''
    (work / "OverlapClassWeightsChecked.lean").write_text(source, encoding="utf-8", newline=chr(10))


def check_grouped_totals(path, population, counts, class_masses):
    """Cross-check the grouped arithmetic. The masses still need a Lean certificate."""
    rows = [line.split() for line in path.read_text(encoding="ascii").splitlines()]
    groups = {int(stage): list(map(int, values)) for stage, *values in rows}
    assert set(groups) == {31, 32, 33, 34, 36, 47, 54}
    for stage in (31, 32, 33, 34, 36):
        buckets = groups[stage]
        assert len(buckets) == 16
        total = 0
        for tag, mass in enumerate(class_masses):
            cell = buckets[4 * tag : 4 * (tag + 1)]
            assert sum(cell) == mass * 12870
            switch_min = (6 - 2 * tag) * 4096
            switch_max = 67032 - 6728 * tag
            total += cell[1] * switch_max + cell[2] * (343000 - switch_min) + cell[3] * 343000
        assert total == counts[TRACKED.index(stage)]
    for stage in (47, 54):
        (overlap,) = groups[stage]
        assert 4824 * (population // 343000) + 4096 * overlap == counts[TRACKED.index(stage)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--jobs", type=int, default=min(20, os.cpu_count() or 1))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--first-overlap", action="store_true")
    mode.add_argument("--constant-overlap", action="store_true")
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    geometry = args.work / "geometry.bin"
    first_population, early_counts, cuts = write_geometry(geometry)
    executable = (args.work / "count_first_good.exe").resolve()
    source = Path(__file__).with_suffix(".cpp")
    subprocess.run([os.environ.get("CXX", "g++"), "-O3", "-march=native", "-std=c++20",
                    "-fopenmp", str(source), "-o", str(executable)], check=True)
    log = args.work / "census.log"
    tag_file = args.work / "overlap-class-tags.bin"
    grouped_file = args.work / "grouped-counts.txt"
    with log.open("w", encoding="ascii") as output:
        cmd = [str(executable), str(geometry)]
        if args.constant_overlap:
            cmd.extend(["--constant-overlap", str(first_population), str(tag_file.resolve()),
                        str(grouped_file.resolve())])
        elif args.first_overlap:
            cmd.append("--first-overlap")
        subprocess.run(cmd, stdout=output, check=True,
                       env=dict(os.environ, OMP_NUM_THREADS=str(args.jobs)))
    rows = log.read_text(encoding="ascii").splitlines()
    class_masses = None
    if args.constant_overlap:
        label, *raw_masses = rows.pop().split()
        assert label == "overlap-classes" and len(raw_masses) == 4
        class_masses = list(map(int, raw_masses))
        assert sum(class_masses) == first_population
        write_overlap_class_certificate(args.work, cuts, np.fromfile(tag_file, np.uint8), class_masses)
    row = rows[-1].split()
    population = int(row[1])
    counts = list(map(int, row[2:14]))
    assert population == first_population * 12870 * 70 ** 3
    counts[:2] = [n * (population // first_population) for n in early_counts]
    # Stage 24 is already counted relative to its preferred setting.
    assert all(0 <= n <= population for n in counts)
    assert counts[3] * 2 < population
    if class_masses is not None:
        assert counts[3] == 12870 * sum(
            mass * (4824 + 8192 * tag) for tag, mass in enumerate(class_masses)
        )
        check_grouped_totals(grouped_file, population, counts, class_masses)
    if args.first_overlap or args.constant_overlap:
        counts[1] = population - counts[1]
        assert all(2 * n <= population for n in counts)
        complemented = {1, 24, 34, 36}
        frequencies = [(stage, n, stage in complemented) for stage, n in zip(TRACKED, counts)]
    else:
        frequencies = [(stage, min(n, population - n), stage == 24 or 2 * n > population)
                       for stage, n in zip(TRACKED, counts)]
    output = {"population": population, "rates": frequencies}
    if class_masses is not None:
        output["first_overlap_class_masses"] = class_masses
    (args.work / "frequencies.json").write_text(json.dumps(output, indent=2) + chr(10), encoding="ascii")

    def entropy(p):
        return -p * log2(p) - (1 - p) * log2(1 - p) if 0 < p < 1 else 0

    coefficient = (61 - len(TRACKED) + sum(entropy(n / population) for _, n, _ in frequencies)) / 4
    label = ("Upper entropy coefficient" if args.first_overlap or args.constant_overlap
             else "Entropy coefficient")
    print(f"Population {population}. {label} {coefficient:.12f}.")


if __name__ == "__main__":
    main()
