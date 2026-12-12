"""Emit Lean checks for the shared 16-wire routes and the two finishers."""

from pathlib import Path

import numpy as np

from emit_counts import block_requests, emit_prefix_check, request_declarations
from emit_finishers import MODULE as FINISHERS, emit_finisher_check, read_counts
from emit_grouped import packet_source, planes, write
from group_second import CUT_SIZE, HALF_PALETTE, PACKET_SIZE, PALETTE_SIZE, SELECTOR_SIZE
from packed_support import pack, scatter, scatter_layers, unpack, write_planes


DIRECTORY = Path("Rubik/Slotnet61GroupedCertificate16")
MODULE = "Rubik.Slotnet61GroupedCertificate16"
NAMESPACE = "Rubik.Cube.Slotnet61.Lookahead.Certificate16"


def emit_slot(inputs, source, index):
    name = f"Slot{index:02}"
    namespace = f"{NAMESPACE}.{name}"
    dependency, term = packet_source(inputs, 16, "slot", index, CUT_SIZE, 64, MODULE, NAMESPACE)
    return write(source, name, f"""module

{dependency}public import Rubik.Slotnet61LookaheadGroupedTailPlanes
import Mathlib.Tactic
meta import Rubik.Slotnet61LookaheadSharedPacket

@[expose] public section

namespace {namespace}

open GroupedTail

set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def data : List Nat := {term}

noncomputable def split : List Nat := data.take 16

noncomputable def label (k : Fin 3) (i : Fin 16) : Nat :=
  data[16 + 16 * k.val + i.val]?.getD 0

theorem length_eq : split.length = 16 := rfl

theorem marked_eq : runPacked coarseSecondSize refinedSplit16 split marked = markedTarget := by
  rw [← runPackedStrict_eq]
  decide +kernel

theorem labels_eq (k : Fin 3) :
    runPacked coarseSecondSize refinedSplit16 split (tagged k) = encodePlanes coarseSecondSize (label k) := by
  rw [← runPackedStrict_eq]
  fin_cases k <;> decide +kernel

end {namespace}
""", DIRECTORY)


def emit_bank(source, count, stages, projection):
    names = [f"Slot{i:02}" for i in range(count)]
    imports = "\n".join(f"public import {MODULE}.{name}" for name in names)
    names.extend([names[0]] * (8 - count))
    splits = ", ".join(f"{name}.split" for name in names)
    labels = ", ".join(f"{name}.label" for name in names)
    checks = "\n".join(
        "  · intro s\n    fin_cases s\n"
        + "\n".join(f"    · exact {name}.{field}" for name in names)
        for field in ("length_eq", "marked_eq", "labels_eq")
    )
    requests = request_declarations(stages, 31, [("prefix", 16), ("left", 7), ("right", 7)])
    support_imports = ""
    support_defs = ""
    if projection is not None:
        support, layers = projection
        path = source / "16-high-moves.bin"
        write_planes(path, CUT_SIZE, (mask for _, mask in layers))
        distances = ", ".join(str(distance) for distance, _ in layers)
        width = int(support.sum())
        support_imports = """public import Rubik.Slotnet61LookaheadPaletteReflection
public import Rubik.Slotnet61LookaheadScatter
meta import Rubik.Slotnet61LookaheadSharedPacket
"""
        support_defs = f"""
def highDistances : List Nat := [{distances}]

noncomputable def highMasks : List Nat :=
  shared_choice_packet% "{path.as_posix()}" {CUT_SIZE} {len(layers)}

noncomputable def expandHighSelector (bits : Nat) : Nat :=
  reflectBlocks coarseSecondSize {HALF_PALETTE}
    (mapPackedBlocks {width} coarseSecondSize
      (scatterPacked (List.zip highDistances highMasks)) {HALF_PALETTE} bits)
"""
    return write(source, "Bank", f"""module

{imports}
public import Rubik.Slotnet61LookaheadCensus
{support_imports}import Mathlib.Tactic

@[expose] public section

namespace {NAMESPACE}

open GroupedTail

noncomputable def bank : Bank where
  split := ![{splits}]
  label := ![{labels}]
  selector := fun _ => 0

theorem prepared : bank.Prepared := by
  constructor
{checks}
{requests}
{support_defs}

end {NAMESPACE}
""", DIRECTORY)


def compact_high_selector(source, j, raw, projection):
    support, layers = projection
    blocks = unpack(raw, SELECTOR_SIZE).reshape(HALF_PALETTE, CUT_SIZE)
    assert not blocks[:, ~support].any()
    compact = blocks[:, support]
    assert all(scatter(layers, pack(short)) == pack(full)
               for short, full in zip(compact, blocks, strict=True))
    width = int(support.sum()) * HALF_PALETTE
    path = source / f"16-selector-{j:02}.high.bin"
    write_planes(path, width, [pack(compact)])
    return path.as_posix(), width


def emit_palette(inputs, source, j, prefix, left_check, right_check, high):
    name = f"Packet{j:02}"
    namespace = f"{NAMESPACE}.{name}"
    path = (inputs / f"16-selector-{j:02}.bin").as_posix()
    if high is not None:
        high_path, width = high
        selection = f"""noncomputable def otherPlanes : List Nat :=
  shared_choice_planes% "{path}" {SELECTOR_SIZE} 3 [0, 1]

noncomputable def compactHigh : List Nat := shared_choice_packet% "{high_path}" {width} 1

noncomputable def selected : Bank :=
  {{bank with selector := ![
    reflectBlocks coarseSecondSize {HALF_PALETTE} (otherPlanes[0]?.getD 0),
    reflectBlocks coarseSecondSize {HALF_PALETTE} (otherPlanes[1]?.getD 0),
    expandHighSelector (compactHigh[0]?.getD 0)]}}"""
    else:
        selection = f"""noncomputable def data : List Nat := shared_choice_packet% "{path}" {SELECTOR_SIZE} 3

noncomputable def selected : Bank :=
  {{bank with selector := fun k => reflectBlocks coarseSecondSize {HALF_PALETTE} (data[k.val]?.getD 0)}}"""
    return write(source, name, f"""module

public import {MODULE}.Bank
public import Rubik.Slotnet61LookaheadPaletteReflection
public import {FINISHERS}
meta import Rubik.Slotnet61LookaheadSharedPacket

@[expose] public section

namespace {namespace}

open GroupedTail

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def palette : Fin paletteSize := ⟨{j}, by decide⟩

{selection}

{left_check}
{right_check}
{prefix}

noncomputable def acts : List Nat := selected.acts left right

noncomputable def row : Census.Row SecondPacketValid secondPacketSize requests where
  palette := palette
  acts := acts
  counts := prefixCounts ++ (leftCounts ++ rightCounts)
  checked := by
    exact Bank.valid (prepared.withSelector _) palette leftLength rightLength
      (Finisher.sorts_of_packed (Finisher.check_sound leftChecked).1)
      (Finisher.sorts_of_packed (Finisher.check_sound rightChecked).1)
  measured := by
    exact Census.measurements_three_eq selected.prefix_length leftLength prefixRequestsBound leftRequestsBound
      prefixMeasured (Finisher.check_sound leftChecked).2 (Finisher.check_sound rightChecked).2

noncomputable def oppositeRow : Census.Row SecondPacketValid secondPacketSize requests where
  palette := Finisher.opposite palette
  acts := selected.acts (Finisher.mirror secondPacketSize left) right
  counts := prefixCounts ++ (leftCounts ++ rightCounts)
  checked := by
    exact Bank.valid (b := selected) (prepared.withSelector _) (Finisher.opposite palette)
      ((Finisher.mirror_length _ left).trans leftLength) rightLength
      (Finisher.Sorts.mirror (g := 1) (Finisher.sorts_of_packed (Finisher.check_sound leftChecked).1)
        leftLength (selected.input_opposite palette))
      (Finisher.sorts_of_packed (Finisher.check_sound rightChecked).1)
  measured := by
    exact Census.measurements_three_eq selected.prefix_length
      ((Finisher.mirror_length _ left).trans leftLength) prefixRequestsBound leftRequestsBound
      prefixMeasured ((Finisher.measurements_mirror _ leftLength (requests := leftRequests)
        (by decide)).trans (Finisher.check_sound leftChecked).2) (Finisher.check_sound rightChecked).2

end {namespace}
""", DIRECTORY)


def reflect_selector(word):
    block_mask = (1 << CUT_SIZE) - 1
    for index in range(HALF_PALETTE):
        block = (word >> (index * CUT_SIZE)) & block_mask
        word |= block << ((PALETTE_SIZE - 1 - index) * CUT_SIZE)
    return word


def emit_grouped_second(inputs, source, stages):
    count = int((inputs / "16-slots.txt").read_text(encoding="utf-8"))
    if not 1 <= count <= 8:
        raise ValueError(f"Invalid number of tail splitter slots: {count}")
    slots = [emit_slot(inputs, source, s) for s in range(count)]
    mask = (1 << PACKET_SIZE) - 1
    copies = mask // ((1 << CUT_SIZE) - 1)
    cut_routes = [
        planes(inputs / f"16-slot-{s:02}.bin", 64, CUT_SIZE)[:16]
        for s in range(count)
    ]
    projection = None
    if count > 4:
        # Only cuts with a fifth route can set the high selector bit.
        changed = 0
        for base, variant in zip(cut_routes[0], cut_routes[4], strict=True):
            changed |= base ^ variant
        if 1 < changed.bit_count() <= CUT_SIZE // 2:
            support = unpack(changed, CUT_SIZE).astype(np.bool_)
            projection = support, scatter_layers(support)
    bank = emit_bank(source, count, stages, projection)
    routes = [[word * copies for word in route] for route in cut_routes]
    routes.extend([routes[0]] * (8 - count))
    packets = []
    finisher_counts = read_counts(inputs, 16, PACKET_SIZE, 14)
    prefix_requests = block_requests(stages, 31, 16)
    left_requests = block_requests(stages, 47, 7)
    right_requests = block_requests(stages, 54, 7)
    for j in range(HALF_PALETTE):
        high = None
        path = inputs / f"16-selector-{j:02}.bin"
        raw = planes(path, 3, SELECTOR_SIZE)
        if projection is not None:
            high = compact_high_selector(source, j, raw[2], projection)
        lo, mid, hi = [reflect_selector(word) for word in raw]
        masks = [
            (lo if s & 1 else mask ^ lo) & (mid if s & 2 else mask ^ mid)
            & (hi if s & 4 else mask ^ hi)
            for s in range(8)
        ]

        def plane(k):
            return sum(mask & route[k] for mask, route in zip(masks, routes, strict=True))

        prefix = emit_prefix_check(
            "secondPacketSize", PACKET_SIZE, prefix_requests, plane, "selected.prefix",
        )
        left = emit_finisher_check(
            "left", "finisher1", "secondPacketSize", PACKET_SIZE, "sideFinish false",
            "selected.finisherInput false palette", "sideTarget", left_requests,
            finisher_counts[j][:7],
        )
        right = emit_finisher_check(
            "right", "finisher2", "secondPacketSize", PACKET_SIZE, "sideFinish true",
            "selected.finisherInput true palette", "sideTarget", right_requests,
            finisher_counts[j][7:],
        )
        packets.append(emit_palette(inputs, source, j, prefix, left, right, high))
    return slots, bank, packets
