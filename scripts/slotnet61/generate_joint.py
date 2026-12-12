"""Generate the exact finite joint lookahead data from the second routing packets."""

import argparse
import json
import os
from pathlib import Path
import subprocess

import numpy as np

from generate import Evaluator, INF, best_routes, finisher_table, network_options

ROOTS = 735471
TAIL_MASKS = 12870
PALETTES = 70
OPTIONS = 8
FEATURE_BITS = 14

# Integer scores define the selector. Their derivation and optimality are not needed.
WEIGHTS = [
    55993, -9802, 28897, 988, 515, -2306, 242, -213, 537, -347, -1195, -860,
    1198, -1177, -81, 567, 714, -35, -1329, 1127, 554, 69, -999, 77,
    -95408, 14, 23, -13, 7, -15, -12,
    30061, 20950, 7125, -10994, 4278, -5108, 181, 746, 2265, -126, -362,
    -2280, 344, -35, 181, 2482, 52181, 302, -118, 464, 82, -12, 2,
    52824, 154, 204, -66, 426, 14, -4,
]


PREFIX_WEIGHTS = [
    55544, -16722, 31750, 4560, 2943, -8445, 1821, -1833, 1712, -724, -3161, -1759,
    1336, -2187, 242, 1038, 1136, 423, -2610, 1530, 1222, 8, -1402, -95,
]

def write_routes(path, net):
    evaluator = Evaluator(24, 8, net)
    costs, words, destinations = best_routes(evaluator, net, PREFIX_WEIGHTS, 24, OPTIONS, True)
    programs = np.where(costs < INF, np.stack(words, axis=1), np.uint32(0xffffffff))
    data = np.empty((ROOTS, OPTIONS, 28), dtype=np.uint8)
    data[:, :, :4] = programs.astype("<u4").copy().view(np.uint8).reshape(ROOTS, OPTIONS, 4)
    data[:, :, 4:] = np.stack(destinations, axis=1)
    data.tofile(path)


def tail_histogram(packets):
    lanes = TAIL_MASKS * PALETTES
    bytes_per_stage = (lanes + 7) // 8
    counts = np.zeros((30, TAIL_MASKS), dtype=np.int64)
    for palette in range(PALETTES):
        path = packets / f"16-{palette:02}.bin"
        packed = np.frombuffer(path.read_bytes(), dtype=np.uint8).reshape(30, bytes_per_stage)
        flags = np.unpackbits(packed, axis=1, count=lanes, bitorder="little")
        counts += flags.reshape(30, PALETTES, TAIL_MASKS).sum(axis=1, dtype=np.int64)
    return counts


def write_scoring(path, finish_net, histogram, masks):
    _, words = finisher_table(finish_net, WEIGHTS[24:31])
    features = masks & ((1 << FEATURE_BITS) - 1)
    scores = histogram.T @ np.array(WEIGHTS[31:], dtype=np.int64)
    multiplicity = np.bincount(features, minlength=1 << FEATURE_BITS)
    totals = np.zeros(1 << FEATURE_BITS, dtype=np.int64)
    np.add.at(totals, features, scores)
    used = multiplicity > 0
    assert (multiplicity <= 2).all()
    totals[used] = 2 * totals[used] // multiplicity[used]
    with path.open("w", encoding="ascii") as output:
        print(*WEIGHTS[:25], file=output)
        print(*map(int, words), file=output)
        print(*map(int, totals), file=output)
        print(*map(int, masks), file=output)


def frequencies(work, packets):
    work.mkdir(parents=True, exist_ok=True)
    net = network_options()
    routes = work / "first-routes.bin"
    scoring = work / "scoring.txt"
    write_routes(routes, net["refinedSplit24"])
    histogram = tail_histogram(packets)
    masks = np.array([mask for mask in range(1 << 16) if mask.bit_count() == 8])
    write_scoring(scoring, net["finishFirst"], histogram, masks)
    executable = work / "count_joint.exe"
    source = Path(__file__).with_name("count_joint.cpp")
    subprocess.run([os.environ.get("CXX", "g++"), "-O3", "-std=c++20", "-fopenmp",
                    str(source), "-o", str(executable)], check=True)
    output = work / "full-count.txt"
    with output.open("w", encoding="ascii") as target:
        subprocess.run([str(executable.resolve()), str(scoring), str(routes), "0", str(ROOTS)],
                       stdout=target, check=True)
    total, first, second = output.read_text(encoding="ascii").splitlines()
    denominator = int(total)
    first = list(map(int, first.split()))
    mass = np.array(list(map(int, second.split())), dtype=np.int64)
    assert denominator == ROOTS * TAIL_MASKS * PALETTES == int(mass[masks].sum())
    second = (histogram @ mass[masks]).tolist()
    counts = []
    for d, values in [(denominator, first), (denominator * PALETTES ** 2, second)]:
        assert all(0 <= n <= d for n in values)
        counts.extend((min(n, d - n), d, 2 * n > d) for n in values)
    (work / "exact-frequencies.json").write_text(json.dumps(counts, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packets", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    frequencies(args.output, args.packets)
