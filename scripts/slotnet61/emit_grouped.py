"""Emit the shared splitter and per-palette checks for the 24-wire phase."""

from pathlib import Path

from emit_counts import count_proofs
from emit_finishers import MODULE as FINISHERS, emit_finisher_check, read_counts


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
    elif kind == "palette" and index >= 35:
        # The ordinal of the complementary four-of-eight mask is 69 - index.
        reference = 69 - index
        stem = f"Packet{reference:02}"
    else:
        return "", f'shared_choice_packet% "{path}" {width} {count}'
    base = (inputs / f"{phase}-{kind}-{reference:02}.bin").as_posix()
    return (
        f"public import {module}.{stem}\n",
        f'delta_choice_packet% "{path}" {width} {count} from "{base}" {namespace}.{stem}.data',
    )


def emit_slot(inputs, source, index):
    name = f"Slot{index:02}"
    namespace = f"{NAMESPACE}.{name}"
    dependency, term = packet_source(inputs, 24, "slot", index, SIZE, 48, MODULE, NAMESPACE)
    return write(source, name, f"""module

{dependency}public import Rubik.Slotnet61LookaheadGroupedPlanes
import Mathlib.Tactic
meta import Rubik.Slotnet61LookaheadSharedPacket

@[expose] public section

namespace {namespace}

open Grouped

set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def data : List Nat := {term}

noncomputable def split : List Nat := data.take 24

noncomputable def labels (k : Fin 3) : Nat :=
  encodePlanes (n := 8) firstPacketSize fun i => data[24 + 8 * k.val + i.val]?.getD 0

theorem length_eq : split.length = 24 := rfl

theorem marked : runPacked firstPacketSize split24 split markedInput = markedOutput := by
  rw [← runPackedStrict_eq]
  decide +kernel

theorem labels_eq (k : Fin 3) :
    headPlane firstPacketSize (runPacked firstPacketSize split24 split (taggedInput k)) = labels k := by
  rw [← runPackedStrict_eq]
  fin_cases k <;> decide +kernel

end {namespace}
""")


def emit_bank(source, slot_count):
    names = [f"Slot{i:02}" for i in range(slot_count)]
    imports = "\n".join(f"public import {MODULE}.{name}" for name in names)
    names.extend([names[0]] * (8 - slot_count))
    splits = ", ".join(f"{name}.split" for name in names)
    labels = ", ".join(f"{name}.labels" for name in names)
    checks = "\n".join(
        f"  · intro s; fin_cases s\n"
        + "\n".join(f"    · exact {name}.{field}" for name in names)
        for field in ("length_eq", "marked", "labels_eq")
    )
    return write(source, "Bank", f"""module

{imports}
import Mathlib.Tactic

@[expose] public section

namespace {NAMESPACE}

open Grouped

set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def bank : Bank where
  split := ![{splits}]
  labels := ![{labels}]
  selector := fun _ _ => 0

theorem prepared : bank.Prepared := by
  constructor
{checks}

end {NAMESPACE}
""")


def emit_grouped(inputs, source, stages):
    slot_count = int((inputs / "24-slots.txt").read_text(encoding="utf-8"))
    if not 1 <= slot_count <= 8:
        raise ValueError(f"Invalid number of splitter slots: {slot_count}")
    slots = [emit_slot(inputs, source, s) for s in range(slot_count)]
    bank = emit_bank(source, slot_count)
    routes = [planes(inputs / f"24-slot-{s:02}.bin", 48)[:24] for s in range(slot_count)]
    routes.extend([routes[0]] * (8 - slot_count))
    packets = []
    counts = []
    finisher_counts = read_counts(inputs, 24, SIZE, 7)
    for j in range(70):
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

        def normalize(stage):
            return (
                "  rw [acts, Bank.acts, List.getElem?_append_right\n"
                f"    ((selected.prefix_length palette).trans_le (by decide : 24 ≤ {stage})), "
                "selected.prefix_length]"
            )

        proofs, values = count_proofs(SIZE, 24, 0, stages, plane)
        check, branches, tail_values = emit_finisher_check(
            "tail", "finisher0", SIZE, "finish 0", "selected.finisherInput palette",
            "finisherTarget", stages, 0, 24, finisher_counts[j], normalize,
        )
        counts.append(values + tail_values)
        dependency, term = packet_source(inputs, 24, "palette", j, SIZE, 3, MODULE, NAMESPACE)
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

noncomputable def data : List Nat := {term}

def palette : Fin paletteSize := ⟨{j}, by decide⟩

noncomputable def selected : Bank :=
  {{bank with selector := fun _ k => data[k.val]?.getD 0}}

{check}

noncomputable def acts : List Nat := selected.acts palette tail

theorem valid : FirstPacketValid palette acts :=
  Bank.valid (prepared.withSelector _) palette tailLength (Finisher.check_sound tailChecked).1

{proofs}
{branches}
end {namespace}
"""))
    return slots, bank, packets, counts
