// Produce untrusted two-offer histogram witnesses, one interval of cuts at a time.
#define main first_good_census_main
#include "count_first_good.cpp"
#undef main
#include <filesystem>
#include <numeric>

constexpr int64_t pairedFallbackPenalty = 735000000;
constexpr unsigned maskCount = 65536;
using TailBitmap = std::array<uint64_t, maskCount / 64>;

struct OfferCell {
    TailBitmap source{};
    unsigned size = 0;

    void addPair(Mask mask) {
        const auto complement = maskCount - 1 - mask;
        source[mask / 64] |= uint64_t(1) << (mask % 64);
        source[complement / 64] |= uint64_t(1) << (complement % 64);
        ++size;
    }
};

int main(int argc, char** argv) {
    const bool partitions = argc == 8 && std::string_view(argv[7]) == "--offer-partitions";
    if (argc != 7 && !partitions) {
        std::cerr << "Usage: offer_histogram GEOMETRY ATLAS CUTS START STOP OUTPUT_DIR [--offer-partitions]\n";
        return 1;
    }
    std::ifstream geometry(argv[1], std::ios::binary), atlas(argv[2], std::ios::binary);
    std::ifstream cutFile(argv[3], std::ios::binary);
    const unsigned start = std::stoul(argv[4]), stop = std::stoul(argv[5]);
    const std::filesystem::path output(argv[6]);
    std::filesystem::create_directories(output);

    std::array<uint32_t, 2> sizes;
    std::array<int, 61> unused;
    std::array<Mask, 6> seeds;
    get(geometry, sizes.data(), sizes.size());
    get(geometry, unused.data(), unused.size());
    get(geometry, seeds.data(), seeds.size());
    assert(start < stop && stop <= sizes[0]);
    std::vector<Mask> mass(sizes[0]), lengths(sizes[0]);
    get(geometry, mass.data(), mass.size());
    get(geometry, lengths.data(), lengths.size());
    std::vector<uint32_t> cuts(sizes[0]);
    get(cutFile, cuts.data(), cuts.size());
    assert(std::is_sorted(cuts.begin(), cuts.end()));
    geometry.seekg(sizeof(Route) * std::accumulate(lengths.begin(), lengths.begin() + start, 0u),
        std::ios::cur);

    std::array<int, 31> prices;
    std::vector<std::array<Mask, 30>> tailCounts(maskCount);
    get(atlas, prices.data(), prices.size());
    get(atlas, tailCounts.data(), tailCounts.size());
    std::vector<Mask> tails;
    std::vector<int> pairedScore(maskCount);
    for (unsigned x = 0, i = 0; x < 256; ++x)
        if (std::popcount(x) == 4) rank8[x] = i++;
    for (unsigned x = 0; x < maskCount; ++x) {
        if (std::popcount(x) != 8) continue;
        if (x < maskCount / 2) tails.push_back(x);
        for (unsigned stage = 0; stage < 30; ++stage)
            pairedScore[x] += prices[stage] *
                (tailCounts[x][stage] + tailCounts[maskCount - 1 - x][stage]);
    }

    std::vector<uint32_t> histogram(maskCount);
    uint64_t labelMass = 0, missedMass = 0, prefixMass = 0;
    std::ofstream manifest(output / "cuts.txt");
    for (unsigned x = start; x < stop; ++x) {
        const unsigned n = lengths[x];
        assert(n > 0 && n <= 35 && mass[x] > 0);
        prefixMass += mass[x];
        std::vector<Route> words(n);
        get(geometry, words.data(), words.size());
        std::vector<Choice> routes;
        for (const auto& word : words) routes.push_back(prepare(word, seeds, 2 * prices[30] * 4900));
        std::vector<unsigned> overlap(n * n);
        for (unsigned a = 0; a < n; ++a)
            for (unsigned b = 0; b < n; ++b)
                overlap[n * a + b] = routes[a].bad.intersect(routes[b].bad);

        std::vector<OfferCell> cells(partitions ? 2 * n : n * n);
        for (Mask y : tails) {
            std::array<int, 35> scores{};
            std::array<Mask, 35> images{};
            unsigned first = 0;
            for (unsigned r = 0; r < n; ++r) {
                images[r] = routes[r].lo[y & 255] | routes[r].hi[y >> 8];
                scores[r] = pairedScore[images[r]] + routes[r].cost;
                if (scores[r] < scores[first]) first = r;
            }
            const auto fallback = scores[first] + pairedFallbackPenalty;
            unsigned second = first;
            int64_t improvement = 0;
            for (unsigned r = 0; r < n; ++r) {
                const auto gain = (6 - overlap[n * first + r]) * std::max(int64_t(0), fallback - scores[r]);
                if (gain > improvement) {
                    improvement = gain;
                    second = r;
                }
            }
            const unsigned c = n * first + second;
            if (partitions) {
                cells[first].addPair(y);
                cells[n + second].addPair(y);
            } else {
                cells[c].addPair(y);
            }
            const unsigned missed = overlap[c];
            const unsigned a = mass[x] * (64 + missed), b = mass[x] * (6 - missed);
            histogram[images[first]] += a;
            histogram[maskCount - 1 - images[first]] += a;
            histogram[images[second]] += b;
            histogram[maskCount - 1 - images[second]] += b;
            labelMass += a * routes[first].primary + b * routes[second].primary;
            missedMass += missed * mass[x];
        }
        const auto count = std::count_if(cells.begin(), cells.end(), [](const auto& cell) {
            return cell.size != 0;
        });
        // A zero cell count denotes two consecutive lists of n offer masks.
        manifest << x << ' ' << cuts[x] << ' ' << mass[x] << ' ' << n << ' '
            << (partitions ? 0 : count) << '\n';
        for (const auto& word : words) {
            manifest << word.word;
            for (auto p : word.pos) manifest << ' ' << unsigned(p);
            manifest << '\n';
        }
        std::ofstream masks(output / ("masks-" + std::to_string(x) + ".bin"), std::ios::binary);
        for (unsigned c = 0; c < cells.size(); ++c) {
            if (!partitions) {
                if (cells[c].size == 0) continue;
                manifest << c / n << ' ' << c % n << ' ' << overlap[c] << '\n';
            }
            masks.write(reinterpret_cast<const char*>(cells[c].source.data()), sizeof(TailBitmap));
        }
        assert(masks);
    }
    assert(manifest);
    uint64_t total = 0;
    for (unsigned y = 0; y < maskCount; ++y) {
        assert(histogram[y] == histogram[maskCount - 1 - y]);
        total += histogram[y];
    }
    assert(total == 140 * tails.size() * prefixMass);
    std::ofstream counts(output / "histogram.bin", std::ios::binary);
    counts.write(reinterpret_cast<const char*>(histogram.data()), histogram.size() * sizeof(uint32_t));
    assert(counts);
    std::cout << "Cuts [" << start << ", " << stop << "): " << prefixMass
        << " prefix mass, " << total / 2 << " paired histogram mass, "
        << labelMass << " label mass, " << missedMass << " missed mass\n";
}
