"""Store the selected 16-wire splitter routes once per cut."""

import numpy as np


CUT_SIZE = 12870
HALF_PALETTE = 35
PALETTE_SIZE = 2 * HALF_PALETTE
SELECTOR_SIZE = CUT_SIZE * HALF_PALETTE
PACKET_SIZE = CUT_SIZE * PALETTE_SIZE
ROUTE_MASK = (1 << 16) - 1


def write_block(path, words, count):
    with path.open("wb") as stream:
        for bit in range(count):
            stream.write(np.packbits((words >> bit) & 1, bitorder="little").tobytes())


def write_grouped_second(output, packets, splitter):
    # A splitter word determines its cut: take the preimages of the first eight wires.
    words = np.empty((PALETTE_SIZE, PACKET_SIZE), dtype=np.uint32)
    used = np.zeros(1 << 16, dtype=bool)
    for j, packet in enumerate(packets):
        words[j] = packet
        used[packet & ROUTE_MASK] = True
    routes = np.flatnonzero(used).astype(np.uint16)
    source = np.broadcast_to(np.arange(16, dtype=np.uint16), (len(routes), 16)).copy()
    for stage, branches in enumerate(splitter):
        for bit, swaps in enumerate(branches):
            branch = ((routes >> stage) & 1) == bit
            for a, b in swaps:
                source[branch, a], source[branch, b] = source[branch, b], source[branch, a]

    masks = np.bitwise_or.reduce(np.uint16(1) << source[:, :8], axis=1)
    cut_masks = np.array([m for m in range(1 << 16) if m.bit_count() == 8], dtype=np.uint16)
    cuts = np.searchsorted(cut_masks, masks)
    labels = np.concatenate(
        (source[:, :8].argsort(axis=1).argsort(axis=1),
         source[:, 8:].argsort(axis=1).argsort(axis=1)),
        axis=1,
    )
    route_bank = np.empty((8, CUT_SIZE), dtype=np.uint16)
    label_bank = np.empty((8, CUT_SIZE, 16), dtype=np.uint8)
    slot_of = np.zeros(1 << 16, dtype=np.uint8)
    next_slot = np.zeros(CUT_SIZE, dtype=np.uint8)
    for route, cut, tags in zip(routes, cuts, labels, strict=True):
        slot = next_slot[cut]
        if slot >= len(route_bank):
            raise ValueError("A cut uses more than eight splitter routes")
        route_bank[slot, cut] = route
        label_bank[slot, cut] = tags
        slot_of[route] = slot
        next_slot[cut] += 1
    if not np.all(next_slot):
        raise ValueError("Some cuts have no selected route")
    slots_used = int(next_slot.max())
    for slot in range(slots_used):
        unused = next_slot <= slot
        route_bank[slot, unused] = route_bank[0, unused]
        label_bank[slot, unused] = label_bank[0, unused]
        path = output / f"16-slot-{slot:02}.bin"
        with path.open("wb") as stream:
            for k in range(16):
                stream.write(np.packbits((route_bank[slot] >> k) & 1, bitorder="little").tobytes())
            for k in range(3):
                flags = (label_bank[slot].T >> k) & 1
                stream.write(np.packbits(flags, axis=1, bitorder="little").tobytes())
    cut_of = np.zeros(1 << 16, dtype=np.uint16)
    cut_of[routes] = cuts
    ranks = np.arange(CUT_SIZE, dtype=np.uint16)
    counts = []
    selectors = []
    for j, packet in enumerate(words):
        prefix = packet & ROUTE_MASK
        if not np.all(cut_of[prefix].reshape(PALETTE_SIZE, CUT_SIZE) == ranks[None, :]):
            raise ValueError("A selected splitter does not match its cut")
        # Complement reverses the order of the four-of-eight masks. A splitter
        # selected for a pair of palettes also serves either complement.
        slots = slot_of[prefix].reshape(PALETTE_SIZE, CUT_SIZE)
        representative = slots[:HALF_PALETTE]
        if not np.array_equal(representative, slots[HALF_PALETTE:][::-1]):
            raise ValueError(f"Right-palette complement changes the splitter for palette {j}")
        if j < HALF_PALETTE:
            selectors.append(representative)
            write_block(output / f"16-selector-{j:02}.bin", representative.ravel(), 3)
        elif not np.array_equal(representative, selectors[PALETTE_SIZE - 1 - j]):
            raise ValueError(f"Left-palette complement changes the splitter for palette {j}")
        counts.append(" ".join(str(np.count_nonzero(packet & (1 << k))) for k in range(16, 30)))
    (output / "16-finisher-counts.txt").write_text("\n".join(counts) + "\n", encoding="utf-8")
    (output / "16-slots.txt").write_text(f"{slots_used}\n", encoding="utf-8")
