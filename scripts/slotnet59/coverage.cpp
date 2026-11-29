#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
#include <iostream>
#include <unordered_map>
#include <vector>

// Build with C++20. On x86-64, -march=native enables BMI2 when available.
// Add -fopenmp to parallelize the dense part. Read the 76 permutations on stdin
// from EmitPermutations.lean. Supply an output path to write the suffix exceptions.
// A second path writes proof checkpoint data into an existing directory:
// stages 38 through 16 contain packed positions, and stages 15 through 2
// contain bitmaps in increasing first-mask order. Words are little endian.

constexpr uint32_t full = (1u << 24) - 1;
constexpr size_t width = 12870;
constexpr size_t rowWords = (width + 63) / 64;
using Perm = std::array<int, 24>;

uint32_t permute(uint32_t mask, const Perm& perm) {
    uint32_t result = 0;
    while (mask) {
        int wire = std::countr_zero(mask);
        mask &= mask - 1;
        result |= 1u << perm[wire];
    }
    return result;
}
Perm invert(const Perm& p) {
    Perm result{};
    for (int i = 0; i < 24; ++i) result[p[i]] = i;
    return result;
}
std::vector<uint32_t> weightEight(int n) {
    std::vector<uint32_t> result;
    for (uint32_t mask = 255; mask < (1u << n);) {
        result.push_back(mask);
        uint32_t low = mask & -mask;
        uint32_t next = mask + low;
        mask = next | (((next ^ mask) >> 2) >> std::countr_zero(low));
    }
    return result;
}

// Rank the complement's wires by their original positions.
uint32_t extract(uint32_t mask, uint32_t keptWires) {
#if defined(__BMI2__)
    return _pext_u32(mask, keptWires);
#else
    uint32_t compressed = 0;
    for (uint32_t bit = 1; keptWires; bit <<= 1) {
        uint32_t wire = keptWires & -keptWires;
        if (mask & wire) compressed |= bit;
        keptWires ^= wire;
    }
    return compressed;
#endif
}

uint32_t deposit(uint32_t mask, uint32_t keptWires) {
#if defined(__BMI2__)
    return _pdep_u32(mask, keptWires);
#else
    uint32_t expanded = 0;
    while (mask && keptWires) {
        uint32_t wire = keptWires & -keptWires;
        if (mask & 1) expanded |= wire;
        keptWires ^= wire;
        mask >>= 1;
    }
    return expanded;
#endif
}

struct RowMapping {
    uint32_t nextRow;
    uint32_t table;
};
struct Transfer {
    std::vector<RowMapping> rows;
    std::vector<std::array<uint16_t, width>> offsets;
};

Transfer prepare(const Perm& perm, const std::vector<uint32_t>& aMasks,
                 const std::vector<uint32_t>& bMasks,
                 const std::vector<uint32_t>& aRank, const std::vector<uint16_t>& bRank) {
    std::unordered_map<uint64_t, uint32_t> tables;
    Transfer transfer;
    transfer.rows.reserve(aMasks.size());
    for (uint32_t a : aMasks) {
        uint32_t destination = permute(a, perm);
        uint32_t remaining = full ^ a;
        uint32_t nextComplement = full ^ destination;
        uint64_t key = 0;
        int i = 0;
        while (remaining) {
            int wire = std::countr_zero(remaining);
            remaining &= remaining - 1;
            uint32_t compressed = extract(1u << perm[wire], nextComplement);
            key |= uint64_t(std::countr_zero(compressed)) << (4 * i++);
        }
        auto [it, inserted] = tables.try_emplace(key, tables.size());
        if (inserted) {
            auto& table = transfer.offsets.emplace_back();
            std::array<uint16_t, 65536> converted{};
            for (uint32_t bits = 1; bits < converted.size(); ++bits) {
                int k = std::countr_zero(bits);
                converted[bits] = converted[bits & (bits - 1)] | (1u << ((key >> (4 * k)) & 15));
            }
            for (size_t j = 0; j < width; ++j) table[j] = bRank[converted[bMasks[j]]];
        }
        transfer.rows.push_back({aRank[destination], it->second});
    }
    return transfer;
}

bool bit(const uint64_t* row, unsigned i) {
    return (row[i >> 6] >> (i & 63)) & 1;
}

bool writeCheckpoint(const std::filesystem::path& directory, int stage, const char* kind,
                     const std::vector<uint64_t>& words) {
    if (directory.empty()) return true;
    if constexpr (std::endian::native != std::endian::little) {
        std::cerr << "Checkpoint export requires a little-endian host\n";
        return false;
    }
    const auto path = directory / (std::to_string(stage) + "." + kind);
    auto pending = path;
    pending += ".pending";
    std::ofstream output(pending, std::ios::binary);
    output.write(reinterpret_cast<const char*>(words.data()), words.size() * sizeof(uint64_t));
    output.close();
    if (!output) return false;
    std::filesystem::rename(pending, path);
    return true;
}

int main(int argc, char** argv) {
    if (argc > 3) {
        std::cerr << "Usage: coverage [exceptions-output [checkpoint-directory]] < permutations\n";
        return 1;
    }
    const std::filesystem::path checkpoints = argc == 3 ? argv[2] : "";
    std::array<std::array<Perm, 2>, 38> stages;
    for (auto& stage : stages) for (auto& p : stage) {
        uint32_t used = 0;
        for (auto& x : p) {
            if (!(std::cin >> x) || x < 0 || x >= 24 || (used & (1u << x))) return 2;
            used |= 1u << x;
        }
    }
    auto aMasks = weightEight(24);
    auto bMasks = weightEight(16);
    if (aMasks.size() != 735471 || bMasks.size() != width) return 3;
    std::vector<uint32_t> aRank(1u << 24);
    std::vector<uint16_t> bRank(1u << 16);
    for (uint32_t i = 0; i < aMasks.size(); ++i) aRank[aMasks[i]] = i;
    for (uint32_t i = 0; i < bMasks.size(); ++i) bRank[bMasks[i]] = i;

    std::vector<uint64_t> frontier{255ull | (0xff00ull << 24)};
    int stage = 37;
    for (; stage >= 14; --stage) {
        Perm p = invert(stages[stage][0]), q = invert(stages[stage][1]);
        std::vector<uint64_t> next;
        next.reserve(frontier.size() * 2);
        for (uint64_t state : frontier) {
            uint32_t a = state & full, b = state >> 24;
            next.push_back(uint64_t(permute(b, p)) << 24 | permute(a, p));
            next.push_back(uint64_t(permute(b, q)) << 24 | permute(a, q));
        }
        std::sort(next.begin(), next.end());
        next.erase(std::unique(next.begin(), next.end()), next.end());
        frontier.swap(next);
        std::cout << "Stage " << stage + 1 << ": " << frontier.size() << " reachable" << std::endl;
        if (stage > 14 && !writeCheckpoint(checkpoints, stage + 1, "positions", frontier)) return 5;
    }
    std::vector<uint64_t> current(aMasks.size() * rowWords), next(current.size());
    for (uint64_t state : frontier) {
        uint32_t a = state & full;
        unsigned rank = bRank[extract(state >> 24, full ^ a)];
        current[uint64_t(aRank[a]) * rowWords + (rank >> 6)] |= 1ull << (rank & 63);
    }
    std::vector<uint64_t>().swap(frontier);
    if (!writeCheckpoint(checkpoints, 15, "rows", current)) return 5;
    for (; stage >= 0; --stage) {
        auto a = prepare(stages[stage][0], aMasks, bMasks, aRank, bRank);
        auto b = prepare(stages[stage][1], aMasks, bMasks, aRank, bRank);
        std::cout << "Stage " << stage + 1 << ": " << a.offsets.size() << " and "
                  << b.offsets.size() << " offset tables" << std::endl;
        uint64_t count = 0;
        #pragma omp parallel for reduction(+:count) schedule(static)
        for (int i = 0; i < int(aMasks.size()); ++i) {
            const auto ra = a.rows[i], rb = b.rows[i];
            const auto& ta = a.offsets[ra.table];
            const auto& tb = b.offsets[rb.table];
            const auto* pa = current.data() + size_t(ra.nextRow) * rowWords;
            const auto* pb = current.data() + size_t(rb.nextRow) * rowWords;
            auto* out = next.data() + size_t(i) * rowWords;
            size_t j = 0;
            for (size_t block = 0; block < rowWords; ++block) {
                uint64_t word = 0;
                for (unsigned k = 0; k < 64 && j < width; ++k, ++j)
                    word |= uint64_t(bit(pa, ta[j]) | bit(pb, tb[j])) << k;
                out[block] = word;
                count += std::popcount(word);
            }
        }
        current.swap(next);
        std::cout << "Stage " << stage + 1 << ": " << count << " reachable" << std::endl;
        if (stage > 0 && !writeCheckpoint(checkpoints, stage + 1, "rows", current)) return 5;
        if (stage == 1 && argc >= 2) {
            std::ofstream missed(argv[1]);
            if (!missed) return 5;
            for (size_t i = 0; i < aMasks.size(); ++i) {
                const auto* row = current.data() + i * rowWords;
                uint32_t a = aMasks[i];
                for (size_t j = 0; j < width; ++j)
                    if (!bit(row, j))
                        missed << (uint64_t(deposit(bMasks[j], full ^ a)) << 24 | a) << char(10);
            }
            if (!missed) return 5;
        }
        if (!stage && count != aMasks.size() * width) return 4;
    }
}
