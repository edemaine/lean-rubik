"""Emit Lean checks for the shared 16-wire routes and the two finishers."""

from pathlib import Path

from emit_counts import count_proofs
from emit_grouped import planes, write
from group_second import CUT_SIZE, PACKET_SIZE


DIRECTORY = Path("Rubik/Slotnet61GroupedCertificate16")
MODULE = "Rubik.Slotnet61GroupedCertificate16"
NAMESPACE = "Rubik.Cube.Slotnet61.Lookahead.Certificate16"


def emit_slot(inputs, source, index):
    name = f"Slot{index:02}"
    path = inputs / f"16-slot-{index:02}.bin"
    namespace = f"{NAMESPACE}.{name}"
    return write(source, name, f"""module

public import Rubik.Slotnet61LookaheadGroupedTailPlanes
import Mathlib.Tactic
meta import Rubik.Slotnet61LookaheadPacket

@[expose] public section

namespace {namespace}

open GroupedTail

set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def data : List Nat := choice_packet% "{path.as_posix()}" {CUT_SIZE} 64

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


def emit_palette(inputs, source, j, proofs):
    name = f"Packet{j:02}"
    namespace = f"{NAMESPACE}.{name}"
    path = inputs / f"16-palette-{j:02}.bin"
    return write(source, name, f"""module

public import {MODULE}.Bank
public import Rubik.Slotnet61LookaheadGroupedTailCheck
meta import Rubik.Slotnet61LookaheadPacket

@[expose] public section

namespace {namespace}

open GroupedTail

set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def data : List Nat := choice_packet% "{path.as_posix()}" {PACKET_SIZE} 18
def palette : Fin paletteSize := ⟨{j}, by decide⟩

noncomputable def selected : Bank :=
  {{bank with selector := fun k => data[k.val]?.getD 0}}

noncomputable def left : List Nat := (data.drop 4).take 7
noncomputable def right : List Nat := data.drop 11
noncomputable def acts : List Nat := selected.acts left right

private theorem leftFinishes :
    runPacked secondPacketSize (sideFinish false) left (selected.finisherInput false palette) = sideTarget := by
  rw [← runPackedStrict_eq]
  decide +kernel

private theorem rightFinishes :
    runPacked secondPacketSize (sideFinish true) right (selected.finisherInput true palette) = sideTarget := by
  rw [← runPackedStrict_eq]
  decide +kernel

theorem valid : SecondPacketValid palette acts :=
  Bank.valid (prepared.withSelector _) palette rfl rfl leftFinishes rightFinishes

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
        [word * copies for word in planes(inputs / f"16-slot-{s:02}.bin", 64, CUT_SIZE)[:16]]
        for s in range(count)
    ]
    routes.extend([routes[0]] * (9 - count))
    packets = []
    counts = []
    for j in range(70):
        lo, mid, hi, extra, *tail = planes(inputs / f"16-palette-{j:02}.bin", 18, PACKET_SIZE)
        masks = [
            (lo if s & 1 else mask ^ lo) & (mid if s & 2 else mask ^ mid)
            & (hi if s & 4 else mask ^ hi) & (mask ^ extra)
            for s in range(8)
        ] + [extra]

        def plane(k):
            if k >= 16:
                return tail[k - 16]
            return sum(mask & route[k] for mask, route in zip(masks, routes, strict=True))

        proofs, values = count_proofs(PACKET_SIZE, 30, 31, stages, plane, strict=True)
        counts.append(values)
        packets.append(emit_palette(inputs, source, j, proofs))
    return slots, bank, packets, counts
