"""Index packed planes by the ranks in a shared subset of lanes."""

import numpy as np


def unpack(word, width):
    data = word.to_bytes((width + 7) // 8, "little")
    return np.unpackbits(np.frombuffer(data, dtype=np.uint8), count=width, bitorder="little")


def pack(plane):
    return int.from_bytes(np.packbits(plane, bitorder="little").tobytes(), "little")


def write_planes(path, width, planes):
    stride = (width + 7) // 8
    with path.open("wb") as stream:
        for plane in planes:
            stream.write(plane.to_bytes(stride, "little"))


def scatter_layers(support):
    """Move each occupied lane from its rank to its position in the support."""
    positions = np.flatnonzero(support)
    ranks = np.arange(len(positions))
    distances = positions - ranks
    # Find the reverse compression by clearing low bits of the displacements.
    # The rounded displacements stay nondecreasing, so adding the distinct
    # ranks keeps the positions strictly increasing after each move.
    layers = []
    for bit in range(int(distances.max(initial=0)).bit_length()):
        distance = 1 << bit
        moved = (distances & distance) != 0
        if not moved.any():
            continue
        positions[moved] -= distance
        assert np.all(positions[1:] > positions[:-1])
        mask = np.zeros(len(support), dtype=np.uint8)
        mask[positions[moved]] = 1
        layers.append((distance, pack(mask)))
    assert np.array_equal(positions, ranks)
    return layers[::-1]


def scatter(layers, word):
    for distance, mask in layers:
        moving = word & mask
        word = (word ^ moving) | (moving << distance)
    return word
