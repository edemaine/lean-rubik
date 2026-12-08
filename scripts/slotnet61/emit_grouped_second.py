"""Emit Lean checks for the shared 16-wire routes and the two finishers."""

from pathlib import Path

from emit_counts import count_proofs
from emit_finishers import MODULE as FINISHERS, emit_finisher_check, read_counts
from emit_grouped import planes, write
from group_second import CUT_SIZE, PACKET_SIZE
from packet_archive import packet_path, packet_term


DIRECTORY = Path("Rubik/Slotnet61GroupedCertificate16")
MODULE = "Rubik.Slotnet61GroupedCertificate16"
NAMESPACE = "Rubik.Cube.Slotnet61.Lookahead.Certificate16"


def emit_slot(inputs, source, index):
    name = f"Slot{index:02}"
    path = packet_path(inputs, f"16-slot-{index:02}.bin")
    namespace = f"{NAMESPACE}.{name}"
    return write(source, name, f"""module

public import Rubik.Slotnet61LookaheadGroupedTailPlanes
import Mathlib.Tactic
meta import Rubik.Slotnet61LookaheadArchive

@[expose] public section

namespace {namespace}

open GroupedTail

set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def data : List Nat := {packet_term(path, CUT_SIZE, 64)}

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


def emit_bank(source, count):
    names = [f"Slot{i:02}" for i in range(count)]
    imports = "\n".join(f"public import {MODULE}.{name}" for name in names)
    names.extend([names[0]] * (9 - count))
    splits = ", ".join(f"{name}.split" for name in names)
    labels = ", ".join(f"{name}.label" for name in names)
    checks = "\n".join(
        "  · intro s\n    fin_cases s\n"
        + "\n".join(f"    · exact {name}.{field}" for name in names)
        for field in ("length_eq", "marked_eq", "labels_eq")
    )
    return write(source, "Bank", f"""module

{imports}
import Mathlib.Tactic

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

end {NAMESPACE}
""", DIRECTORY)


def emit_palette(inputs, source, j, proofs, left_check, right_check):
    name = f"Packet{j:02}"
    namespace = f"{NAMESPACE}.{name}"
    path = packet_path(inputs, f"16-palette-{j:02}.bin")
    return write(source, name, f"""module

public import {MODULE}.Bank
public import Rubik.Slotnet61LookaheadGroupedTailCheck
public import {FINISHERS}
meta import Rubik.Slotnet61LookaheadArchive

@[expose] public section

namespace {namespace}

open GroupedTail

set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def data : List Nat := {packet_term(path, PACKET_SIZE, 4)}
def palette : Fin paletteSize := ⟨{j}, by decide⟩

noncomputable def selected : Bank :=
  {{bank with selector := fun k => data[k.val]?.getD 0}}

{left_check}
{right_check}

noncomputable def acts : List Nat := selected.acts left right

theorem valid : SecondPacketValid palette acts :=
  Bank.valid (prepared.withSelector _) palette leftLength rightLength
    (Finisher.check_sound leftChecked).1 (Finisher.check_sound rightChecked).1

{proofs}
end {namespace}
""", DIRECTORY)


def emit_grouped_second(inputs, source, stages):
    count = int((inputs / "16-slots.txt").read_text(encoding="utf-8"))
    if not 1 <= count <= 9:
        raise ValueError(f"Invalid number of tail splitter slots: {count}")
    slots = [emit_slot(inputs, source, s) for s in range(count)]
    bank = emit_bank(source, count)
    mask = (1 << PACKET_SIZE) - 1
    copies = mask // ((1 << CUT_SIZE) - 1)
    routes = [
        [word * copies for word in planes(packet_path(inputs, f"16-slot-{s:02}.bin"), 64, CUT_SIZE)[:16]]
        for s in range(count)
    ]
    routes.extend([routes[0]] * (9 - count))
    packets = []
    counts = []
    finisher_counts = read_counts(inputs, 16, PACKET_SIZE, 14)
    for j in range(70):
        path = packet_path(inputs, f"16-palette-{j:02}.bin")
        lo, mid, hi, extra = planes(path, 4, PACKET_SIZE)
        masks = [
            (lo if s & 1 else mask ^ lo) & (mid if s & 2 else mask ^ mid)
            & (hi if s & 4 else mask ^ hi) & (mask ^ extra)
            for s in range(8)
        ] + [extra]

        def plane(k):
            return sum(mask & route[k] for mask, route in zip(masks, routes, strict=True))

        def normalize(stage):
            first = (
                "  rw [acts, Bank.acts, List.append_assoc, List.getElem?_append_right\n"
                f"    (selected.prefix_length.trans_le (by decide : 16 ≤ {stage})), "
                "selected.prefix_length]\n"
            )
            if stage < 23:
                return first + (
                    "  rw [List.getElem?_append_left\n"
                    f"    ((by decide : {stage} - 16 < 7).trans_eq leftLength.symm)]"
                )
            return first + (
                "  rw [List.getElem?_append_right\n"
                f"    (leftLength.trans_le (by decide : 7 ≤ {stage} - 16)), leftLength]"
            )

        proofs, values = count_proofs(PACKET_SIZE, 16, 31, stages, plane, strict=True)
        left, left_branches, left_counts = emit_finisher_check(
            "left", "finisher1", PACKET_SIZE, "sideFinish false",
            "selected.finisherInput false palette", "sideTarget", stages, 31, 16,
            finisher_counts[j][:7], normalize,
        )
        right, right_branches, right_counts = emit_finisher_check(
            "right", "finisher2", PACKET_SIZE, "sideFinish true",
            "selected.finisherInput true palette", "sideTarget", stages, 31, 23,
            finisher_counts[j][7:], normalize,
        )
        counts.append(values + left_counts + right_counts)
        packets.append(emit_palette(inputs, source, j, proofs + left_branches + right_branches,
                                    left, right))
    return slots, bank, packets, counts
