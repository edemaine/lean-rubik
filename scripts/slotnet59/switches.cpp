// Generate the relative sixteen-wire switch bank as Lean source on stdout.
// Build with C++20. The generated file checks each diagram with decide +kernel.
// Pass --wire-keys to supply the sixteen-wire permutations on stdin.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <numeric>
#include <set>
#include <string>
#include <vector>

struct Layer {
    int distance;
    std::vector<bool> lower;
};

std::vector<Layer> switches(const std::vector<int>& source) {
    int n = source.size();
    if (n == 1) return {};
    if (n == 2) return {{1, {source[0] == 1, false}}};
    std::vector<int> inverse(n), color(n, -1);
    for (int i = 0; i < n; ++i) inverse[source[i]] = i;
    // Each input pair and each output pair must send one lane to each half.
    for (int i = 0; i < n; ++i) {
        if (color[i] != -1) continue;
        color[i] = 0;
        std::vector<int> todo{i};
        while (!todo.empty()) {
            int x = todo.back();
            todo.pop_back();
            for (int y : {x ^ 1, source[inverse[x] ^ 1]}) {
                if (color[y] == color[x]) throw std::logic_error("conflicting pair colors");
                if (color[y] == -1) {
                    color[y] = 1 - color[x];
                    todo.push_back(y);
                }
            }
        }
    }
    Layer output{1, std::vector<bool>(n)}, input{1, std::vector<bool>(n)};
    std::vector<int> inner[2] = {std::vector<int>(n / 2), std::vector<int>(n / 2)};
    for (int i = 0; i < n; ++i) inner[color[source[i]]][i / 2] = source[i] / 2;
    for (int i = 0; i < n; i += 2) {
        output.lower[i] = color[source[i]] == 1;
        input.lower[i] = color[i] == 1;
    }
    auto left = switches(inner[0]), right = switches(inner[1]);
    std::vector<Layer> result{std::move(output)};
    for (size_t j = 0; j < left.size(); ++j) {
        Layer merged{left[j].distance * 2, std::vector<bool>(n)};
        for (int i = 0; i < n / 2; ++i) {
            merged.lower[2 * i] = left[j].lower[i];
            merged.lower[2 * i + 1] = right[j].lower[i];
        }
        result.push_back(std::move(merged));
    }
    result.push_back(std::move(input));
    return result;
}

std::string toHex(const std::vector<bool>& bits) {
    std::string result;
    constexpr char alphabet[] = "0123456789abcdef";
    for (int i = int(bits.size()) - 4; i >= 0; i -= 4) {
        unsigned digit = 0;
        for (int j = 0; j < 4; ++j) digit |= unsigned(bits[i + j]) << j;
        if (digit || !result.empty()) result += alphabet[digit];
    }
    return result.empty() ? "0" : result;
}


void emit(const std::vector<int>& wires, const std::vector<unsigned>& masks,
          const std::vector<int>& rank, size_t index) {
    std::vector<int> permutation(16384);
    for (size_t i = 0; i < masks.size(); ++i) {
        unsigned bits = 0;
        for (int wire = 0; wire < 16; ++wire)
            bits |= ((masks[i] >> wires[wire]) & 1u) << wire;
        permutation[i] = rank[bits];
    }
    for (size_t i = masks.size(); i < permutation.size(); ++i) permutation[i] = i;
    auto layers = switches(permutation);
    for (std::size_t i = 0; i < permutation.size(); ++i) {
        auto v = i;
        for (const auto& step : layers) {
            if (step.lower[v]) v += step.distance;
            else if (v >= std::size_t(step.distance) && step.lower[v-step.distance]) v -= step.distance;
        }
        if (v != std::size_t(permutation[i])) throw std::logic_error("incorrect route");
    }
    std::cout << "def wire" << index << " : List (Fin 16) := [";
    for (size_t i = 0; i < wires.size(); ++i) {
        if (i) std::cout << ", ";
        std::cout << wires[i];
    }
    std::cout << "]" << std::endl;
    std::cout << "def wires" << index << " (i : Fin 16) : Fin 16 := wire" << index
              << "[i.val]?.getD 0" << std::endl;
    std::cout << "def layers" << index << " : List Layer := [" << std::endl;
    bool first = true;
    for (const auto& layer : layers) {
        auto bits = toHex(layer.lower);
        if (bits == "0") continue;
        if (!first) std::cout << "," << std::endl;
        first = false;
        std::cout << "  ⟨" << layer.distance << ", 0x" << bits << "⟩";
    }
    std::cout << std::endl << "]" << std::endl;
    std::cout << "def checked" << index << " : VerifiedShuffle :=" << std::endl
              << "  ⟨wires" << index << ", layers" << index << ", by decide +kernel⟩"
              << std::endl << std::endl;
}

uint64_t wireKey(const std::vector<int>& wires) {
    uint64_t key = 0;
    for (int wire : wires) key = 16 * key + wire;
    return key;
}

void emitLookup(const std::vector<uint64_t>& keys, size_t first, size_t last, int indent) {
    std::string spaces(indent, ' ');
    if (first + 1 == last) {
        std::cout << spaces << "if key == " << keys[first] << " then some checked" << first
                  << " else none\n";
        return;
    }
    size_t middle = first + (last - first) / 2;
    std::cout << spaces << "if key < " << keys[middle] << " then\n";
    emitLookup(keys, first, middle, indent + 2);
    std::cout << spaces << "else\n";
    emitLookup(keys, middle, last, indent + 2);
}

int main(int argc, char** argv) {
    std::vector<unsigned> masks;
    std::vector<int> rank(65536);
    for (unsigned i = 0; i < 65536; ++i) if (std::popcount(i) == 8) {
        rank[i] = masks.size();
        masks.push_back(i);
    }
    std::set<std::vector<int>> bank;
    if (argc == 1) {
        std::vector<int> base(16);
        std::iota(base.begin(), base.end(), 0);
        bank.insert(base);
        for (int a = 0; a < 16; ++a) for (int b = a + 1; b < 16; ++b) {
            auto sw = base, left = base, right = base;
            std::swap(sw[a], sw[b]);
            std::rotate(left.begin()+a, left.begin()+a+1, left.begin()+b+1);
            std::rotate(right.begin()+a, right.begin()+b, right.begin()+b+1);
            bank.insert(sw);
            bank.insert(left);
            bank.insert(right);
        }
    } else if (argc == 2 && std::string(argv[1]) == "--wire-keys") {
        std::vector<int> wires(16);
        while (std::cin >> wires[0]) {
            for (int i = 1; i < 16; ++i) if (!(std::cin >> wires[i])) return 2;
            unsigned seen = 0;
            for (int wire : wires) {
                if (wire < 0 || wire >= 16 || (seen & (1u << wire))) return 2;
                seen |= 1u << wire;
            }
            bank.insert(wires);
        }
        if (!std::cin.eof() || bank.empty()) return 2;
    } else {
        std::cerr << "Usage: switches [--wire-keys]\n";
        return 1;
    }
    std::cout << "module\n\npublic import Rubik.Slotnet59PackedReplay\n\n"
              << "@[expose] public section\n\n"
              << "open Rubik.Cube.Slotnet59 Rubik.PackedChoose Rubik.PackedBitPerm" << std::endl
              << "set_option maxRecDepth 32768" << std::endl
              << "set_option maxHeartbeats 0" << std::endl << std::endl;
    std::vector<uint64_t> keys;
    for (const auto& wires : bank) {
        emit(wires, masks, rank, keys.size());
        keys.push_back(wireKey(wires));
    }
    // All keys have the same width, so the set's lexicographic order is numeric order.
    // Use transparent Nat tests so the kernel can reduce the resulting lookup.
    std::cout << "def lookupWireKey (key : Nat) : Option VerifiedShuffle :=\n";
    emitLookup(keys, 0, keys.size(), 2);
    std::cout << "\ndef verifiedBankLookup (wires : List (Fin 16)) : Option VerifiedShuffle :=\n"
              << "  lookupWireKey (wires.foldl (fun key wire => 16 * key + wire.val) 0)\n";
    std::cerr << bank.size() << " relative wire permutations" << std::endl;
}
