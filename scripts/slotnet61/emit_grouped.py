"""Emit the shared splitter and per-palette checks for the 24-wire phase."""

from pathlib import Path

import numpy as np

from emit_counts import block_requests, emit_prefix_check, request_declarations
from emit_finishers import MODULE as FINISHERS, emit_finisher_check, read_counts
from packed_support import pack, scatter, scatter_layers, unpack, write_planes


SIZE = 735471
MASK = (1 << SIZE) - 1
DIRECTORY = Path("Rubik/Slotnet61GroupedCertificate24")
MODULE = "Rubik.Slotnet61GroupedCertificate24"
NAMESPACE = "Rubik.Cube.Slotnet61.Lookahead.Certificate24"


def planes(path, count, size=SIZE):
    stride = (size + 7) // 8
    data = path.read_bytes()
    if len(data) != count * stride:
        raise ValueError(f"Wrong number of planes in {path}")
    return [
        int.from_bytes(data[i:i + stride], "little")
        for i in range(0, len(data), stride)
    ]


def write(source, name, code, directory=DIRECTORY):
    module = directory / (name + ".lean")
    path = source / module
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(code, encoding="utf-8", newline="\n")
    return module


def packet_source(inputs, phase, kind, index, width, count, module, namespace):
    path = (inputs / f"{phase}-{kind}-{index:02}.bin").as_posix()
    if kind == "slot" and index > 0:
        reference, stem = 0, "Slot00"
    else:
        return "", f'shared_choice_packet% "{path}" {width} {count}'
    base = (inputs / f"{phase}-{kind}-{reference:02}.bin").as_posix()
    return (
        f"public import {module}.{stem}\n",
        f'delta_choice_packet% "{path}" {width} {count} from "{base}" {namespace}.{stem}.data',
    )


def emit_slot(inputs, source, index, projection=None):
    name = f"Slot{index:02}"
    namespace = f"{NAMESPACE}.{name}"
    definitions = ""
    if projection is None:
        dependency, term = packet_source(inputs, 24, "slot", index, SIZE, 24, MODULE, NAMESPACE)
    else:
        dependency, definitions = projection
        term = "List.zipWith (fun base delta => base ^^^ expand delta) Slot00.data deltas"
    return write(source, name, f"""module

{dependency}public import Rubik.Slotnet61LookaheadGroupedPlanes
import Mathlib.Tactic
meta import Rubik.Slotnet61LookaheadSharedPacket

@[expose] public section

namespace {namespace}

open Grouped

set_option maxHeartbeats 0
set_option maxRecDepth 65536

{definitions}
noncomputable def data : List Nat := {term}

noncomputable def split : List Nat := data

theorem length_eq : split.length = 24 := rfl

theorem marked : runPacked firstPacketSize refinedSplit24 split markedInput = markedOutput := by
  rw [← runPackedStrict_eq]
  decide +kernel

end {namespace}
""")


def emit_slots(inputs, source, routes):
    slots = []
    projections = {}
    base = routes[0]
    for index, route in enumerate(routes):
        deltas = [unpack(p ^ q, SIZE) for p, q in zip(route, base, strict=True)]
        support = np.any(deltas, axis=0)
        active = int(support.sum())
        projection = None
        if 1 < active <= SIZE // 2:
            parent = next(reversed(projections), None)
            containing = projections[parent][0] if parent is not None else np.ones(SIZE, dtype=bool)
            assert not np.any(support & ~containing)
            layers = scatter_layers(support[containing])
            compact = [pack(d[support]) for d in deltas]
            assert all(scatter(layers, p) == pack(d[containing])
                       for p, d in zip(compact, deltas, strict=True))
            projections[index] = support, layers, parent
            root = source / f"24-slot{index:02}"
            masks = root.with_suffix(".moves.bin")
            payload = root.with_suffix(".deltas.bin")
            write_planes(masks, int(containing.sum()), (m for _, m in layers))
            write_planes(payload, active, compact)
            distances = ", ".join(str(d) for d, _ in layers)
            dependency = (
                f"public import {MODULE}.Slot{parent if parent is not None else 0:02}\n"
                "public import Rubik.Slotnet61LookaheadScatter\n"
            )
            expand = "scatterPacked (List.zip distances moveMasks) bits"
            if parent is not None:
                expand = f"Slot{parent:02}.expand ({expand})"
            definitions = f"""def distances : List Nat := [{distances}]

noncomputable def moveMasks : List Nat :=
  shared_choice_packet% "{masks.as_posix()}" {int(containing.sum())} {len(layers)}

noncomputable def expand (bits : Nat) : Nat := {expand}

noncomputable def deltas : List Nat :=
  shared_choice_packet% "{payload.as_posix()}" {active} 24
"""
            projection = dependency, definitions
        slots.append(emit_slot(inputs, source, index, projection))
    return slots, projections


def selector_data(inputs, source, j, middle, projections):
    if 2 not in projections:
        dependency, term = packet_source(inputs, 24, "palette", j, SIZE, 3, MODULE, NAMESPACE)
        return dependency, f"noncomputable def data : List Nat := {term}"
    support, layers, parent = projections[2]
    plane = unpack(middle, SIZE)
    assert not np.any(plane[~support])
    compact = pack(plane[support])
    expanded = scatter(layers, compact)
    while parent is not None:
        _, layers, parent = projections[parent]
        expanded = scatter(layers, expanded)
    assert expanded == middle
    original = inputs / f"24-palette-{j:02}.bin"
    inner = source / f"24-selector-{j:02}.middle.bin"
    width = int(support.sum())
    write_planes(inner, width, [compact])
    return "", f"""noncomputable def outerPlanes : List Nat :=
  shared_choice_planes% "{original.as_posix()}" {SIZE} 3 [0, 2]

noncomputable def middlePlane : List Nat :=
  shared_choice_packet% "{inner.as_posix()}" {width} 1

noncomputable def data : List Nat :=
  [outerPlanes[0]?.getD 0, Slot02.expand (middlePlane[0]?.getD 0), outerPlanes[1]?.getD 0]"""


def emit_bank(source, slot_count, stages):
    names = [f"Slot{i:02}" for i in range(slot_count)]
    imports = "\n".join(f"public import {MODULE}.{name}" for name in names)
    names.extend([names[0]] * (8 - slot_count))
    splits = ", ".join(f"{name}.split" for name in names)
    checks = "\n".join(
        f"  · intro s; fin_cases s\n"
        + "\n".join(f"    · exact {name}.{field}" for name in names)
        for field in ("length_eq", "marked")
    )
    requests = request_declarations(stages, 0, [("prefix", 24), ("tail", 7)])
    return write(source, "Bank", f"""module

{imports}
public import Rubik.Slotnet61LookaheadCensus
import Mathlib.Tactic

@[expose] public section

namespace {NAMESPACE}

open Grouped

set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def bank : Bank where
  split := ![{splits}]
  selector := fun _ _ => 0

theorem prepared : bank.Prepared := by
  constructor
{checks}
{requests}

end {NAMESPACE}
""")


def emit_grouped(inputs, source, stages):
    slot_count = int((inputs / "24-slots.txt").read_text(encoding="utf-8"))
    if not 1 <= slot_count <= 8:
        raise ValueError(f"Invalid number of splitter slots: {slot_count}")
    routes = [planes(inputs / f"24-slot-{s:02}.bin", 24) for s in range(slot_count)]
    slots, projections = emit_slots(inputs, source, routes)
    bank = emit_bank(source, slot_count, stages)
    routes.extend([routes[0]] * (8 - slot_count))
    packets = []
    finisher_counts = read_counts(inputs, 24, SIZE, 7)
    prefix_requests = block_requests(stages, 0, 24)
    tail_requests = block_requests(stages, 24, 7)
    for j in range(35):
        name = f"Packet{j:02}"
        namespace = f"{NAMESPACE}.{name}"
        path = inputs / f"24-palette-{j:02}.bin"
        lo, mid, hi = planes(path, 3)
        # Count each rare bit on the route represented by the selector planes.
        masks = [
            (lo if s & 1 else MASK ^ lo)
            & (mid if s & 2 else MASK ^ mid)
            & (hi if s & 4 else MASK ^ hi)
            for s in range(8)
        ]

        def plane(stage):
            return sum(mask & route[stage] for mask, route in zip(masks, routes, strict=True))

        prefix = emit_prefix_check(
            "firstPacketSize", SIZE, prefix_requests, plane, "selected.prefix palette",
        )
        dependency, data = selector_data(inputs, source, j, mid, projections)
        check = emit_finisher_check(
            "tail", "finisher0", "firstPacketSize", SIZE, "refinedFinish 0", "selected.finisherInput palette",
            "finisherTarget", tail_requests, finisher_counts[j],
        )
        packets.append(write(source, name, f"""module

{dependency}public import {MODULE}.Bank
public import Rubik.Slotnet61LookaheadGroupedCheck
public import {FINISHERS}
meta import Rubik.Slotnet61LookaheadSharedPacket

@[expose] public section

namespace {namespace}

open Grouped

set_option maxHeartbeats 0
set_option maxRecDepth 65536

{data}

def palette : Fin paletteSize := ⟨{j}, by decide⟩

noncomputable def selected : Bank :=
  {{bank with selector := fun _ k => data[k.val]?.getD 0}}

{check}
{prefix}

noncomputable def acts : List Nat := selected.acts palette tail

noncomputable def row : Census.Row FirstPacketValid firstPacketSize requests where
  palette := palette
  acts := acts
  counts := prefixCounts ++ tailCounts
  checked := by
    exact Bank.valid (prepared.withSelector _) palette tailLength
      (Finisher.sorts_of_packed (Finisher.check_sound tailChecked).1)
  measured := by
    exact Census.measurements_append_eq (selected.prefix_length palette) prefixRequestsBound
      prefixMeasured (Finisher.check_sound tailChecked).2

noncomputable def oppositeRow : Census.Row FirstPacketValid firstPacketSize requests where
  palette := Finisher.opposite palette
  acts := selected.acts (Finisher.opposite palette) (Finisher.mirror firstPacketSize tail)
  counts := prefixCounts ++ tailCounts
  checked := by
    exact Bank.valid (b := selected) (prepared.withSelector _) (Finisher.opposite palette)
      ((Finisher.mirror_length _ tail).trans tailLength)
      (Finisher.Sorts.mirror (g := 0) (Finisher.sorts_of_packed (Finisher.check_sound tailChecked).1)
        tailLength (Bank.input_opposite (b := selected) (prepared.withSelector _) palette rfl))
  measured := by
    exact Census.measurements_append_eq (selected.prefix_length palette) prefixRequestsBound
      prefixMeasured ((Finisher.measurements_mirror _ tailLength (requests := tailRequests)
        (by decide)).trans (Finisher.check_sound tailChecked).2)

end {namespace}
"""))
    return slots, bank, packets
