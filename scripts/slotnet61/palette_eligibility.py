"""Compute provisional palette eligibility masses by backward propagation.

Only color states leading to exceptional terminal palettes are stored.
Each state stores counts rather than words. Complementary palettes
share one state, with twice its mass.
Requires NumPy and is run from the repository root.
"""

import json

import numpy as np

from generate import Evaluator, network_options, permute


def combine(left, right, frequency):
    keys = np.concatenate((left, right))
    counts = np.tile(frequency, 2)
    order = np.argsort(keys)
    keys, counts = keys[order], counts[order]
    starts = np.flatnonzero(np.r_[True, keys[1:] != keys[:-1]])
    return keys[starts], np.add.reduceat(counts, starts, dtype=np.uint8)


def pull_colored(keys, swaps):
    moved = permute(keys, swaps[::-1] + [(a + 24, b + 24) for a, b in swaps[::-1]])
    group = moved & (2**24 - 1)
    return np.minimum(moved, moved ^ (group << 24))


def backward_counts(network, keys, pull):
    counts = np.ones(len(keys), dtype=np.uint8)
    # Separate the final backward step to retain the stage-two on count.
    for stage in range(23, 2, -1):
        left, right = (pull(keys, swaps) for swaps in network[stage])
        keys, counts = combine(left, right, counts)
    left, right = (pull(keys, swaps) for swaps in network[2])
    all_keys, all_count = combine(left, right, counts)
    on_count = np.zeros(len(all_keys), dtype=np.uint8)
    on_count[np.searchsorted(all_keys, right)] = counts
    return all_keys, all_count, on_count


def main():
    network = network_options()["split24"]
    first = Evaluator(24, 8, network)
    states = np.arange(first.population)
    for stage in range(2):
        (off, on), n = first.transitions[stage]
        branch = off[states] == n if stage == 0 else on[states] < n
        states = np.where(branch, on[states], off[states])
    mass = np.bincount(states)
    exceptional = np.array([255 | (tip << 24) for tip in (23, 86, 106)], dtype=np.uint64)
    colored, bad, bad_on = backward_counts(network, exceptional, pull_colored)
    cuts, total, total_on = backward_counts(network, np.array([255], dtype=np.uint32),
                                           lambda keys, swaps: permute(keys, swaps[::-1]))
    index = np.searchsorted(cuts, colored & (2**24 - 1))
    n, on = total[index], total_on[index]
    missing = bad == n
    assert np.all(bad <= n) and np.all(bad_on <= on)
    eligible = np.where(missing, n, n - bad)
    eligible_on = np.where(missing, on, on - bad_on)
    weight = 2 * mass[index]

    def bins(keys, weights):
        return np.bincount(keys, weights=weights, minlength=36).astype(np.int64)

    # Start with every palette eligible, then correct the exceptional states.
    counts = 70 * bins(total, mass) - bins(n, weight) + bins(eligible, weight)
    on_counts = 70 * bins(total, mass * total_on) - bins(n, weight * on) + bins(eligible, weight * eligible_on)
    assert counts.sum() == 70 * first.population
    print(json.dumps({
        "eligible_mass": counts.tolist(),
        "stage_two_off_mass": (counts * np.arange(36) - on_counts).tolist(),
        "stage_two_on_mass": on_counts.tolist(),
        "fallback_mass": int(weight[missing].sum()),
    }, indent=2))


if __name__ == "__main__":
    main()
