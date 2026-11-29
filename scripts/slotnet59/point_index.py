"""Find a successor bucket index for an exported sparse position."""

from array import array
from bisect import bisect_left


BUCKET_WIDTH = 128


def read_permutations(path):
    wires = tuple(map(int, path.read_text().split()))
    permutations = tuple(wires[i:i + 24] for i in range(0, len(wires), 24))
    if len(permutations) != 76 or any(sorted(p) != list(range(24)) for p in permutations):
        raise ValueError("expected 76 permutations of the 24 source wires")
    return permutations


def permutation_tables(permutation):
    return tuple(tuple(
        sum(((byte >> bit) & 1) << permutation[start + bit] for bit in range(8))
        for byte in range(256)
    ) for start in range(0, 24, 8))


def permute(key, tables):
    x, y, z = tables
    return (x[key & 255] | y[(key >> 8) & 255] | z[(key >> 16) & 255] |
            (x[(key >> 24) & 255] | y[(key >> 32) & 255] | z[key >> 40]) << 24)


def successor_hints(path, permutations):
    successor = array("Q")
    with path.open("rb") as file:
        successor.fromfile(file, path.stat().st_size // successor.itemsize)
    tables = tuple(map(permutation_tables, permutations))

    def hint(key):
        for choice, option in enumerate(tables):
            after = permute(key, option)
            rank = bisect_left(successor, after)
            if rank < len(successor) and successor[rank] == after:
                return (rank % BUCKET_WIDTH) * 2 + choice
        raise ValueError(f"neither option reaches the successor checkpoint for {key:#x}")

    return hint
