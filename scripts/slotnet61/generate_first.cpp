// Emit the 24-wire packets by minimizing the fixed weighted score over all splitter routes.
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
#include <vector>

using U = std::uint32_t;
using Cost = std::array<int, 31>;
using Positions = std::array<std::uint8_t, 8>;
constexpr U programs = 1 << 24;
constexpr int population = 735471;
constexpr int paletteSize = 70;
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
    for (int x = 0; x < population; ++x) {
        // An initial route bounds every palette case by the same finisher-cost range.
        const auto start = words.begin() + offset[x], stop = words.begin() + offset[x + 1];
        U initial = *std::min_element(start, stop, [&](U a, U b) { return score[a] < score[b]; });
        int cutoff = score[initial] + maxTip - minTip;
        std::array<int, paletteSize> best;
        std::array<U, paletteSize> selected;
        for (int i = 0; i < paletteSize; ++i) {
            auto out = image[permutation[initial]][i];
            best[i] = score[initial] + tipScore[out];
            selected[i] = initial | tipWord[out];
        }
        for (auto it = start; it != stop; ++it) {
            U word = *it;
            int cost = score[word];
            if (word == initial || cost >= cutoff || permutation[word] == permutation[initial])
                continue;
            for (int i = 0; i < paletteSize; ++i) {
                auto out = image[permutation[word]][i];
                int now = cost + tipScore[out];
                if (now < best[i]) {
                    best[i] = now;
                    selected[i] = word | tipWord[out];
                }
            }
        }
        std::copy(selected.begin(), selected.end(), witness.begin() + std::size_t(x) * paletteSize);
    }
}

int main(int argc, char **argv) {
    assert(argc == 2);
    read_net(split);
    read_net(finish);
    Cost weights;
    for (auto &v : weights)
        std::cin >> v;
    assert(std::cin);
    prepare();
    std::vector<U> witness(std::size_t(population) * paletteSize);
    choose_routes(weights, witness);
    constexpr std::size_t bytes = (population + 7) / 8;
    std::filesystem::create_directories(argv[1]);
    for (int j = 0; j < paletteSize; ++j) {
        std::ostringstream filename;
        filename << "24-" << std::setfill('0') << std::setw(2) << j << ".bin";
        std::ofstream out(std::filesystem::path(argv[1]) / filename.str(), std::ios::binary);
        std::vector<std::uint8_t> packet(bytes * 31);
        for (int r = 0; r < population; ++r) {
            U word = witness[std::size_t(r) * paletteSize + j];
            for (; word; word &= word - 1)
                packet[bytes * std::countr_zero(word) + r / 8] |= 1u << (r % 8);
        }
        out.write(reinterpret_cast<const char *>(packet.data()), packet.size());
        assert(out);
    }
    return 0;
}
