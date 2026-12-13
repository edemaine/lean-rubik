// Select and pack 24-wire splitters shared by complementary palettes.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint32_t;
using Cost = std::array<int, 24>;
using Positions = std::array<std::uint8_t, 8>;
constexpr U programs = 1 << 24;
constexpr int population = 735471;
constexpr int paletteSize = 70;
constexpr int halfPalette = paletteSize / 2;
// One primary route and one alternative per exceptional palette pair.
constexpr std::size_t bankSlots = 4;
std::array<std::array<std::array<std::uint8_t, 24>, 2>, 24> split;
std::array<std::array<std::array<std::uint8_t, 8>, 2>, 7> finish;
std::vector<U> mask(programs), group(programs);
std::vector<std::uint16_t> permutation(programs);
std::vector<U> offset(population + 1), words(programs);
std::vector<std::array<std::uint8_t, paletteSize>> image(40320);
std::vector<U> permutationCode(programs);
std::array<U, 128> endMask;
std::array<int, 256> paletteIndex;
std::array<U, paletteSize> palette;

template <class Net> void read_net(Net &net) {
    for (auto &stage : net)
        for (auto &branch : stage) {
            for (auto &index : branch) {
                int value;
                std::cin >> value;
                index = value;
            }
        }
}

void enumerate(int stage, Positions positions, U word) {
    if (stage < 0) {
        U bits = 0, code = 0;
        for (auto p : positions)
            bits |= 1u << p;
        for (int i = 0; i < 8; ++i)
            code |= std::popcount(bits & ((1u << positions[i]) - 1)) << (3 * i);
        mask[word] = bits;
        permutation[word] = permutationCode[code];
        return;
    }
    for (int option = 0; option < 2; ++option) {
        Positions next;
        for (int i = 0; i < 8; ++i)
            next[i] = split[stage][option][positions[i]];
        enumerate(stage - 1, next, word | (U(option) << stage));
    }
}

void prepare() {
    paletteIndex.fill(-1);
    for (int i = 0, j = 0; i < 256; ++i)
        if (std::popcount(U(i)) == 4) {
            palette[j] = i;
            paletteIndex[i] = j++;
        }
    std::array<int, 8> p;
    std::iota(p.begin(), p.end(), 0);
    U index = 0;
    do {
        U code = 0;
        for (int i = 0; i < 8; ++i)
            code |= U(p[i]) << (3 * i);
        permutationCode[code] = index;
        for (int i = 0; i < paletteSize; ++i) {
            U bits = 0;
            for (int j = 0; j < 8; ++j)
                bits |= ((palette[i] >> p[j]) & 1) << j;
            image[index][i] = paletteIndex[bits];
        }
        ++index;
    } while (std::next_permutation(p.begin(), p.end()));
    enumerate(23, Positions{0, 1, 2, 3, 4, 5, 6, 7}, 0);
    // Group programs by the increasing eight-of-24 input mask.
    for (U i = 0, j = 0; i < programs; ++i)
        if (std::popcount(i) == 8)
            group[i] = j++;
    for (auto bits : mask)
        ++offset[group[bits] + 1];
    std::partial_sum(offset.begin(), offset.end(), offset.begin());
    auto fill = offset;
    for (U word = 0; word < programs; ++word)
        words[fill[group[mask[word]]]++] = word;
    for (U word = 0; word < 128; ++word) {
        U bits = 15;
        for (int s = 6; s >= 0; --s) {
            U next = 0;
            for (int i = 0; i < 8; ++i)
                next |= ((bits >> i) & 1) << finish[s][(word >> s) & 1][i];
            bits = next;
        }
        endMask[word] = paletteIndex[bits];
    }
    assert(std::adjacent_find(offset.begin(), offset.end()) == offset.end());
}

void choose_routes(const Cost &weights, std::vector<U> &witness) {
    std::vector<int> score(programs);
    for (int s = 0; s < 24; ++s) {
        for (U i = 0; i < (1u << s); ++i)
            score[(1u << s) + i] = score[i] + weights[s];
    }
    // The 64 words with the first finisher bit off reach 64 distinct palettes.
    // The six missing palettes form three complementary pairs.
    constexpr U missing = 128;
    std::array<U, paletteSize> finisher;
    finisher.fill(missing);
    for (U word = 0; word < 128; word += 2) {
        assert(finisher[endMask[word]] == missing);
        finisher[endMask[word]] = word;
    }
    for (int p = 0; p < halfPalette; ++p)
        assert((finisher[p] == missing) == (finisher[paletteSize - 1 - p] == missing));

    for (int x = 0; x < population; ++x) {
        const auto start = words.begin() + offset[x], stop = words.begin() + offset[x + 1];
        auto cheaper = [&](U a, U b) { return score[a] < score[b]; };
        U initial = *std::min_element(start, stop, cheaper);
        for (int p = 0; p < halfPalette; ++p) {
            U route = initial;
            if (finisher[image[permutation[initial]][p]] == missing) {
                auto best = stop;
                for (auto it = start; it != stop; ++it) {
                    if (finisher[image[permutation[*it]][p]] != missing &&
                        (best == stop || cheaper(*it, *best)))
                        best = it;
                }
                if (best == stop)
                    throw std::runtime_error("No splitter reaches an accepted finisher palette");
                route = *best;
            }
            for (int input : {p, paletteSize - 1 - p}) {
                U tail = finisher[image[permutation[route]][input]];
                witness[std::size_t(x) * paletteSize + input] = route | (tail << 24);
            }
        }
    }
}

constexpr std::size_t bytes = (population + 7) / 8;

void set_bitplanes(std::vector<std::uint8_t> &packet, U word, int offset, int lane) {
    for (; word; word &= word - 1)
        packet[bytes * (offset + std::countr_zero(word)) + lane / 8] |= 1u << (lane % 8);
}

void write_packet(const std::filesystem::path &dir, const char *prefix, int index,
                  const std::vector<std::uint8_t> &packet) {
    std::ostringstream filename;
    filename << prefix << std::setfill('0') << std::setw(2) << index << ".bin";
    std::ofstream out(dir / filename.str(), std::ios::binary);
    out.write(reinterpret_cast<const char *>(packet.data()), packet.size());
    assert(out);
}

void write_grouped(const std::filesystem::path &dir, const std::vector<U> &witness) {
    constexpr U splitterMask = programs - 1;
    std::array<std::vector<std::uint8_t>, bankSlots> splitPackets;
    std::array<std::vector<std::uint8_t>, halfPalette> palettePackets;
    std::array<std::array<int, 7>, paletteSize> finisherCounts{};
    for (auto &packet : splitPackets)
        packet.resize(bytes * 24);
    for (auto &packet : palettePackets)
        packet.resize(bytes * 3);
    int slotsUsed = 0;
    for (int lane = 0; lane < population; ++lane) {
        std::array<U, bankSlots> routes;
        int count = 0;
        for (int j = 0; j < paletteSize; ++j) {
            const U word = witness[std::size_t(lane) * paletteSize + j];
            const U route = word & splitterMask;
            const int slot = std::find(routes.begin(), routes.begin() + count, route) - routes.begin();
            if (slot == count) {
                if (count == int(routes.size()))
                    throw std::logic_error("More than four splitter routes for one cut");
                routes[count++] = route;
            }
            if (j < halfPalette)
                set_bitplanes(palettePackets[j], slot, 0, lane);
            for (U tail = word >> 24; tail; tail &= tail - 1)
                ++finisherCounts[j][std::countr_zero(tail)];
        }
        slotsUsed = std::max(slotsUsed, count);
        // Each unused slot reuses a valid route so the same check applies to the whole packet.
        for (int s = count; s < int(routes.size()); ++s)
            routes[s] = routes[0];
        for (int s = 0; s < int(routes.size()); ++s)
            set_bitplanes(splitPackets[s], routes[s], 0, lane);
    }
    for (int s = 0; s < slotsUsed; ++s)
        write_packet(dir, "24-slot-", s, splitPackets[s]);
    for (int j = 0; j < halfPalette; ++j)
        write_packet(dir, "24-palette-", j, palettePackets[j]);
    std::ofstream counts(dir / "24-finisher-counts.txt");
    for (const auto &row : finisherCounts) {
        for (int k = 0; k < int(row.size()); ++k)
            counts << row[k] << (k + 1 == int(row.size()) ? '\n' : ' ');
    }
    assert(counts);
    std::ofstream manifest(dir / "24-slots.txt");
    manifest << slotsUsed << '\n';
    assert(manifest);
}

int main(int argc, char **argv) {
    assert(argc == 2 || (argc == 3 && std::string(argv[2]) == "--grouped"));
    read_net(split);
    read_net(finish);
    Cost weights;
    for (auto &v : weights)
        std::cin >> v;
    assert(std::cin);
    prepare();
    std::vector<U> witness(std::size_t(population) * paletteSize);
    choose_routes(weights, witness);
    std::filesystem::create_directories(argv[1]);
    if (argc == 3) {
        write_grouped(argv[1], witness);
        return 0;
    }
    for (int j = 0; j < paletteSize; ++j) {
        std::vector<std::uint8_t> packet(bytes * 31);
        for (int r = 0; r < population; ++r)
            set_bitplanes(packet, witness[std::size_t(r) * paletteSize + j], 0, r);
        write_packet(argv[1], "24-", j, packet);
    }
    return 0;
}
