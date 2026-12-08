"""Compress grouped route packets and recover their original bit planes."""

import argparse
import lzma
from pathlib import Path
import re
import sys


def reference(path):
    match = re.fullmatch(r"(16|24)-(slot|palette)-(\d\d)\.pkt", path.name)
    if match:
        phase, kind, index = match.groups()
        j = int(index)
        if kind == "slot" and j > 0:
            return path.with_name(f"{phase}-slot-00.pkt")
        # The increasing order of four-of-eight masks reverses under complement.
        if kind == "palette" and 35 <= j < 70:
            return path.with_name(f"{phase}-palette-{69 - j:02}.pkt")
    return None


def xor_packet(left, right):
    if len(left) != len(right):
        raise ValueError("Splitter slots must have the same size")
    bits = int.from_bytes(left, "little") ^ int.from_bytes(right, "little")
    return bits.to_bytes(len(left), "little")


def decode(path, size):
    payload = path.read_bytes()
    mode = payload[:1]
    if mode not in (b"\x00", b"\x01"):
        raise ValueError(f"Invalid packet encoding for {path}")
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=64 << 20)
    data = decoder.decompress(payload[1:], max_length=size + 1)
    if len(data) != size or not decoder.eof or decoder.unused_data:
        raise ValueError(f"Incorrect compressed packet length for {path}")
    return data, mode == b"\x01"


def read_packet(path, size):
    if path.suffix == ".pkt":
        data, delta = decode(path, size)
        if delta:
            base = reference(path)
            if base is None:
                raise ValueError(f"Packet has no reference for {path}")
            original, base_delta = decode(base, size)
            if base_delta:
                raise ValueError(f"Packet reference must be stored directly: {base}")
            return xor_packet(data, original)
        return data
    data = path.read_bytes()
    if len(data) != size:
        raise ValueError(f"Incorrect packet length for {path}")
    return data


def packet_path(directory, filename):
    raw = directory / filename
    return raw if raw.is_file() else raw.with_suffix(".pkt")


def packet_term(path, lanes, stages):
    name = "archived_choice_packet" if path.suffix == ".pkt" else "choice_packet"
    return f'{name}% "{path.as_posix()}" {lanes} {stages}'


def archive_grouped(directory):
    paths = []
    for phase, max_slots in ((24, 8), (16, 9)):
        count = int((directory / f"{phase}-slots.txt").read_text(encoding="utf-8"))
        if not 1 <= count <= max_slots:
            raise ValueError(f"Invalid splitter slot count for phase {phase}")
        paths.extend(directory / f"{phase}-slot-{s:02}.bin" for s in range(count))
        paths.extend(directory / f"{phase}-palette-{j:02}.bin" for j in range(70))
    for path in paths:
        target = path.with_suffix(".pkt")
        base = reference(target)
        data = path.read_bytes()
        direct = lzma.compress(data, preset=3)
        payload = b"\x00" + direct
        if base:
            delta = lzma.compress(xor_packet(data, base.with_suffix(".bin").read_bytes()), preset=3)
            if len(delta) < len(direct):
                payload = b"\x01" + delta
        temporary = target.with_suffix(".pkt.tmp")
        temporary.write_bytes(payload)
        temporary.replace(target)
    for path in paths:
        path.unlink()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("size", type=int)
    args = parser.parse_args()
    if args.size < 0:
        parser.error("size must be nonnegative")
    sys.stdout.buffer.write(read_packet(args.packet, args.size))
