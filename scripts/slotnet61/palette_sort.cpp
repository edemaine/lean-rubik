// Produce candidate swap layers that sort the palette occurrence columns.
// Lean checks that these layers permute the rows and that the output is sorted.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Lane = uint32_t;
using Masks = std::vector<std::vector<uint64_t>>;

static void mark(Masks& masks, unsigned layer, Lane lane) {
    masks[layer][lane / 64] |= uint64_t{1} << (lane % 64);
}

// Pair the output switches and the input switches alternately around each
// cycle. The coloring determines the two half-size permutations. At depth d
// each half occupies one residue class modulo 2^d in the original table.
static void route(const std::vector<Lane>& source, unsigned depth, unsigned logWidth,
                  Lane residue, Masks& masks) {
    const Lane n = static_cast<Lane>(source.size());
    if (n == 2) {
        if (source[0] != 0) mark(masks, depth, residue);
        return;
    }
    std::vector<Lane> inverse(n);
    for (Lane out = 0; out < n; ++out) inverse[source[out]] = out;
    std::vector<int8_t> half(n, -1);
    for (Lane start = 0; start < n; ++start) {
        Lane out = start;
        while (half[out] == -1) {
            half[out] = 0;
            half[out ^ 1] = 1;
            out = inverse[source[out ^ 1] ^ 1];
        }
    }
    std::vector<Lane> parts[2] = {std::vector<Lane>(n / 2), std::vector<Lane>(n / 2)};
    for (Lane out = 0; out < n; ++out) {
        const Lane in = source[out];
        const unsigned side = half[out];
        if ((in & 1) == 0 && side == 1) mark(masks, depth, residue + (in << depth));
        if ((out & 1) == 0 && side == 1) {
            mark(masks, 2 * logWidth - 2 - depth, residue + (out << depth));
        }
        parts[side][out / 2] = in / 2;
    }
    route(parts[0], depth + 1, logWidth, residue, masks);
    route(parts[1], depth + 1, logWidth, residue | (Lane{1} << depth), masks);
}

struct Row {
    uint64_t key;
    Lane lane;
};

static std::vector<Row> readRows(const std::filesystem::path& path, Lane count, unsigned wires) {
    std::ifstream in(path, std::ios::binary);
    std::vector<Row> rows(count);
    for (Lane i = 0; i < count; ++i) rows[i] = {i >= count / 2, i};
    std::vector<uint8_t> column((count + 7) / 8);
    for (unsigned flag = 0; flag < 2 * wires; ++flag) {
        in.read(reinterpret_cast<char*>(column.data()), column.size());
        if (!in) throw std::runtime_error("Missing input column");
        const unsigned digit = flag < wires ? wires + 1 + flag : flag - wires + 1;
        for (Lane i = 0; i < count; ++i) {
            rows[i].key |= uint64_t((column[i / 8] >> (i % 8)) & 1) << digit;
        }
    }
    if (in.peek() != EOF) throw std::runtime_error("Unexpected input data");
    return rows;
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "Usage: palette-sort INPUT COUNT WIRES OUTPUT_DIRECTORY\n";
        return 2;
    }
    const Lane count = std::stoul(argv[2]);
    const unsigned wires = std::stoul(argv[3]);
    if (wires == 0 || wires > 24 || count == 0 || count > (Lane{1} << 27)) return 2;
    const Lane headers = Lane{1} << wires;
    const unsigned logWidth = std::max(6, std::bit_width(count + headers - 1));
    const Lane width = Lane{1} << logWidth;
    const std::filesystem::path output = argv[4];
    std::filesystem::create_directories(output);

    auto rows = readRows(argv[1], count, wires);
    std::sort(rows.begin(), rows.end(), [](const Row& a, const Row& b) { return a.key < b.key; });
    std::cerr << "Sorted " << count << " occurrence rows\n";
    std::vector<Lane> source(width);
    Lane next = 0;
    Lane occurrence = 0;
    for (Lane group = 0; group < headers; ++group) {
        source[next++] = count + group;
        while (occurrence < count && (rows[occurrence].key >> (wires + 1)) == group) {
            source[next++] = rows[occurrence++].lane;
        }
    }
    if (next != count + headers) throw std::runtime_error("Invalid group key");
    std::iota(source.begin() + next, source.end(), next);
    rows.clear();
    rows.shrink_to_fit();

    Masks masks(2 * logWidth - 1, std::vector<uint64_t>(width / 64));
    route(source, 0, logWidth, 0, masks);
    std::ofstream order(output / "order.bin", std::ios::binary);
    order.write(reinterpret_cast<const char*>(source.data()), source.size() * sizeof(Lane));
    std::ofstream packet(output / "swaps.bin", std::ios::binary);
    for (const auto& mask : masks) {
        packet.write(reinterpret_cast<const char*>(mask.data()), mask.size() * sizeof(uint64_t));
    }
    std::cout << width << ' ' << masks.size() << '\n';
    return !order || !packet;
}
