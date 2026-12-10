"""Emit kernel checks for the rare branch counts, and assemble their totals."""

import argparse
from pathlib import Path
import re


def rare_stages():
    source = Path("Rubik/Slotnet61LookaheadParameters.lean").read_text(encoding="utf-8")
    return {
        int(stage): (int(numerator), marked)
        for stage, numerator, marked in re.findall(
            r"\| (\d+) => ⟨\d+, \d+, \d+, \d+, (\d+), \d+, (true|false)⟩", source
        )
    }


def count_proofs(size, length, offset, stages, plane):
    block = []
    proofs = []
    mask = (1 << size) - 1
    for i in range(length):
        if offset + i not in stages:
            block.append(0)
            continue
        _, complement = stages[offset + i]
        raw = plane(i) & mask
        count = raw.bit_count() if complement == "false" else size - raw.bit_count()
        block.append(count)
        proofs.append(f"""theorem branch{i} :
    packetBranchCount {size} (acts[{i}]?.getD 0) {complement} = {count} := by
  decide +kernel
""")
    return "\n".join(proofs), block


def block_requests(stages, offset, length):
    return [(i, stages[offset + i][1]) for i in range(length) if offset + i in stages]


def request_declarations(stages, offset, blocks):
    """Declare each block's local indices and their concatenation."""
    declarations = []
    for index, (name, length) in enumerate(blocks):
        requests = ", ".join(f"({i}, {flip})" for i, flip in block_requests(stages, offset, length))
        declarations.append(f"def {name}Requests : List (Nat × Bool) := [{requests}]")
        if index + 1 < len(blocks):
            declarations.append(f"""theorem {name}RequestsBound :
    {name}Requests.all (fun request => request.1 < {length}) = true := by decide""")
        offset += length
    combined = f"{blocks[-1][0]}Requests"
    for name, length in reversed(blocks[:-1]):
        combined = f"{name}Requests ++ Census.shiftRequests {length} ({combined})"
    declarations.append(f"def requests : List (Nat × Bool) :=\n  {combined}")
    return "\n\n".join(declarations)


def emit_prefix_check(width, size, requests, plane, prefix, representative=None):
    if representative is None:
        mask = (1 << size) - 1
        counts = [(plane(i) & mask).bit_count() for i, _ in requests]
        values = ", ".join(str(size - n if flip == "true" else n)
                           for n, (_, flip) in zip(counts, requests, strict=True))
        expected = f"[{values}]"
        proof = "by\n    rw [← Census.strictMeasurements_eq]\n    decide +kernel"
    else:
        expected = f"{representative}.prefixCounts"
        proof = f"{representative}.prefixMeasured"
    return f"""def prefixCounts : List Nat := {expected}

theorem prefixMeasured :
    Finisher.measurements {width} prefixRequests ({prefix}) = prefixCounts :=
  {proof}
"""


def emit_count(inputs, source, phase, index, size, length, offset, stages):
    directory = source / "Rubik" / f"Slotnet61Certificate{phase}"
    module = f"Rubik.Slotnet61Certificate{phase}.Packet{index:02}"
    namespace = f"Rubik.Cube.Slotnet61.Lookahead.Certificate{phase}.Packet{index:02}"
    file = inputs / f"{phase}-{index:02}.bin"
    packet = file.read_bytes()
    stride = (size + 7) // 8
    assert len(packet) == length * stride
    proofs, block = count_proofs(
        size, length, offset, stages,
        lambda i: int.from_bytes(packet[stride * i : stride * (i + 1)], "little"),
    )
    head = f"""module

public import {module}
public import Rubik.Slotnet61LookaheadCount

@[expose] public section

namespace {namespace}

set_option maxHeartbeats 0
set_option maxRecDepth 65536

"""
    p = directory / f"Count{index:02}.lean"
    p.write_text(head + proofs + f"\nend {namespace}\n", encoding="utf-8", newline="\n")
    return p.relative_to(source).as_posix(), block


def namespace(phase, index):
    return f"Certificate{phase}.Packet{index:02}"


def emit_phase(output, stages, counts, phase, name, offset, grouped=False):
    packet_module = "Packet" if grouped else "Count"
    certificate = f"Slotnet61{'Grouped' if grouped else ''}Certificate{phase}"
    imports = "\n".join(
        f"public import Rubik.{certificate}.{packet_module}{index:02}"
        for index in range(70)
    )
    valid = f"{name.title()}PacketValid"
    width = f"{name}PacketSize"
    requests = f"{name}Requests"
    rows = f"{name}Census"
    row_length = f"{rows}Length"
    indices = sorted(i for i in stages if (i < 31) == (name == "first"))
    cert = f"Certificate{phase}"
    fields = (f"{cert}.requests" if grouped else
              "[" + ", ".join(f"({i - offset}, {stages[i][1]})" for i in indices) + "]")
    lines = [f"""module

public import Rubik.Slotnet61LookaheadCensus
{imports}
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Certified

open Finset

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def {requests} : List (Nat × Bool) := {fields}

noncomputable def {rows} : List (Census.Row {valid} {width} {requests}) := ["""]
    for j in range(70):
        packet = namespace(phase, j)
        comma = "," if j < 69 else ""
        if grouped:
            lines.append(f"  {packet}.row" + comma)
            continue
        route = f"{packet}.acts"
        proof = f"{valid}.ofCheck {packet}.valid"
        values = ", ".join(str(counts[j][i - offset]) for i in indices)
        lines.append(f"  ⟨⟨{j}, by decide⟩, {route}, [{values}], {proof},")
        for i in indices:
            lines.append(f"    Census.measure_cons (acts := {route}) {packet}.branch{i - offset} (")
        lines.append("    rfl" + ")" * len(indices) + "⟩" + comma)
    lines.append(f"""]

theorem {row_length} : {rows}.length = paletteSize := rfl

theorem {rows}Order : {rows}.map (fun row => row.palette.val) = List.range paletteSize := by
  decide +kernel

noncomputable def {name}Choices (j : Fin paletteSize) : List Nat :=
  (Census.lookup {rows} {row_length} j).acts

theorem {name}Valid (j : Fin paletteSize) :
    {valid} j ({name}Choices j) :=
  Census.lookup_valid {rows} {row_length} {rows}Order j""")
    for position, i in enumerate(indices):
        numerator, complement = stages[i]
        expr = f"packetTotal {width} {name}Choices {i - offset} {complement}"
        lines.append(f"""
theorem count{i} : {expr} ≤ {numerator} := by
  calc
    _ = ∑ j : Fin paletteSize, ((Census.lookup {rows} {row_length} j).counts[{position}]?).getD 0 :=
      Census.total_eq {rows} {row_length} {position} rfl
    _ ≤ _ := by decide +kernel""")
    condition = "i.val < 31" if name == "first" else "31 ≤ i.val"
    stage = "i.val" if name == "first" else "(i.val - 31)"
    stages_list = ", ".join(map(str, indices))
    lines.append(f"""
theorem {name}Counts (i : Fin 61) (hi : {condition}) (hs : (parameters i).limit < (parameters i).width) :
    packetTotal {name}PacketSize {name}Choices {stage} (parameters i).complement ≤
      (parameters i).numerator := by
  have h : i.val ∈ [{stages_list}] :=
    (by decide : ∀ i : Fin 61, {condition} → (parameters i).limit < (parameters i).width →
      i.val ∈ [{stages_list}]) i hi hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with {" | ".join("h" for _ in indices)}""")
    for i in indices:
        lines.append(f"  · have e : i = {i} := Fin.ext h")
        lines.append("    subst i")
        lines.append(f"    exact count{i}")
    lines.append("\nend Rubik.Cube.Slotnet61.Lookahead.Certified\n")
    path = output / "Rubik" / certificate / "All.lean"
    path.write_text("\n".join(lines), encoding="utf-8", newline="\n")


def emit_assembly(output, stages, counts=None, grouped_first=False, grouped_second=False):
    emit_phase(output, stages, None if grouped_first else counts[24], 24, "first", 0, grouped_first)
    emit_phase(output, stages, None if grouped_second else counts[16], 16, "second", 31, grouped_second)
    path = output / "Rubik" / "Slotnet61LookaheadCertified.lean"
    text = Path(__file__).with_name("Certified.lean").read_text(encoding="utf-8")
    if not grouped_first:
        text = text.replace("Rubik.Slotnet61GroupedCertificate24.All", "Rubik.Slotnet61Certificate24.All")
    if not grouped_second:
        text = text.replace("Rubik.Slotnet61GroupedCertificate16.All", "Rubik.Slotnet61Certificate16.All")
    path.write_text(text, encoding="utf-8", newline="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    stages = rare_stages()
    counts = {24: [], 16: []}
    for phase, size, length, offset in [(24, 735471, 31, 0), (16, 900900, 30, 31)]:
        for j in range(70):
            path, local_counts = emit_count(args.inputs, args.output, phase, j, size, length, offset, stages)
            counts[phase].append(local_counts)
            print(path)
    emit_assembly(args.output, stages, counts)


if __name__ == "__main__":
    main()
