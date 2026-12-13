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
#include <string>
#include <vector>

using U = std::uint32_t;
using Cost = std::array<int, 31>;
using Positions = std::array<std::uint8_t, 8>;
constexpr U programs = 1 << 24;
constexpr int population = 735471;
constexpr int paletteSize = 70;
constexpr int halfPalette = paletteSize / 2;
constexpr std::size_t bankSlots = 8;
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

// Retain at most eight shared routes for the cut. A discarded route
// affects the generator's score only. Lean checks every emitted choice.
template <class Price>
void limit_routes(std::array<U, halfPalette> &selected, Price cost) {
    std::vector<U> unique;
    for (U word : selected)
        if (std::find(unique.begin(), unique.end(), word) == unique.end())
            unique.push_back(word);
    if (unique.size() <= bankSlots) return;
    std::vector<std::array<int, halfPalette>> totals;
    for (U word : unique) {
        std::array<int, halfPalette> costs;
        for (int p = 0; p < halfPalette; ++p)
            costs[p] = cost(word, p);
        totals.push_back(costs);
    }
    while (unique.size() > bankSlots) {
        // Charge each route the additional cost of reassigning its palettes.
        std::vector<int> penalty(unique.size());
        for (int p = 0; p < halfPalette; ++p) {
            std::size_t best = 0;
            int next = 1 << 28;
            for (std::size_t r = 1; r < unique.size(); ++r) {
                if (totals[r][p] < totals[best][p]) {
                    next = totals[best][p];
                    best = r;
                } else {
                    next = std::min(next, totals[r][p]);
                }
            }
            penalty[best] += next - totals[best][p];
        }
        const auto r = std::min_element(penalty.begin(), penalty.end()) - penalty.begin();
        unique.erase(unique.begin() + r);
        totals.erase(totals.begin() + r);
    }
    for (int p = 0; p < halfPalette; ++p) {
        std::size_t r = 0;
        for (std::size_t i = 1; i < unique.size(); ++i)
            if (totals[i][p] < totals[r][p])
                r = i;
        selected[p] = unique[r];
    }
}

void choose_routes(const Cost &weights, std::vector<U> &witness) {
    constexpr int inf = 1 << 28;
    std::vector<int> score(programs);
    for (int s = 0; s < 24; ++s) {
        for (U i = 0; i < (1u << s); ++i)
            score[(1u << s) + i] = score[i] + weights[s];
    }
    std::array<int, paletteSize> tipScore;
    tipScore.fill(inf);
    std::array<U, paletteSize> tipWord;
    for (U word = 0; word < 128; ++word) {
        int c = 0;
        for (int i = 0; i < 7; ++i)
            if (word & (1u << i))
                c += weights[24 + i];
        U idx = endMask[word];
        if (c < tipScore[idx]) {
            tipScore[idx] = c;
            tipWord[idx] = word << 24;
        }
    }
    int minTip = *std::min_element(tipScore.begin(), tipScore.end());
    int maxTip = *std::max_element(tipScore.begin(), tipScore.end());
    assert(maxTip < inf);
    std::array<int, paletteSize> pairCost;
    for (int p = 0; p < paletteSize; ++p)
        pairCost[p] = tipScore[p] + tipScore[paletteSize - 1 - p];
    const int minPair = *std::min_element(pairCost.begin(), pairCost.end());
    for (int x = 0; x < population; ++x) {
        const auto start = words.begin() + offset[x], stop = words.begin() + offset[x + 1];
        U initial = *std::min_element(start, stop, [&](U a, U b) { return score[a] < score[b]; });
        int cutoff = score[initial] + maxTip - minTip;
        // Complementary palettes share the splitter but finish independently.
        auto cost = [&](U word, int p) {
            const auto &output = image[permutation[word]];
            return 2 * score[word] + pairCost[output[p]];
        };
        std::array<int, halfPalette> best;
        std::array<U, halfPalette> selected;
        // A cheapest splitter with minimum finishing cost is already optimal.
        // With just the first finisher switch priced, only three pairs can improve.
        std::array<int, halfPalette> exceptions;
        int exceptionCount = 0;
        for (int p = 0; p < halfPalette; ++p) {
            best[p] = cost(initial, p);
            selected[p] = initial;
            if (pairCost[image[permutation[initial]][p]] > minPair)
                exceptions[exceptionCount++] = p;
        }
        for (auto it = start; it != stop; ++it) {
            U word = *it;
            if (word == initial || score[word] >= cutoff || permutation[word] == permutation[initial])
                continue;
            for (int j = 0; j < exceptionCount; ++j) {
                int p = exceptions[j];
                int now = cost(word, p);
                if (now < best[p]) {
                    best[p] = now;
                    selected[p] = word;
                }
            }
        }
        if (1 + exceptionCount > int(bankSlots))
            limit_routes(selected, cost);
        for (int p = 0; p < paletteSize; ++p) {
            U word = selected[std::min(p, paletteSize - 1 - p)];
            witness[std::size_t(x) * paletteSize + p] = word | tipWord[image[permutation[word]][p]];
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
                assert(count < int(routes.size()));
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
