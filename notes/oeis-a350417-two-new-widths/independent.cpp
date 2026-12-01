// Exhaustive search for OEIS A350417, using flat runs and local-valley subset sums.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <memory>

using Mask = std::uint64_t;

struct Run {
    int width;
    int height;
};

struct Profile {
    std::array<Run, 63> runs;
    int count = 0;

    void append(int width, int height) {
        if (width == 0) return;
        if (count > 0 && runs[count - 1].height == height) {
            runs[count - 1].width += width;
        } else {
            runs[count++] = {width, height};
        }
    }
};

struct Square {
    int x;
    int y;
    int side;
};

class Search {
public:
    explicit Search(int width) : width(width), best(width) {
        smallSums[0] = 1;
        for (unsigned mask = 1; mask < smallSums.size(); ++mask) {
            int side = std::countr_zero(mask) + 1;
            Mask previous = smallSums[mask & (mask - 1)];
            smallSums[mask] = previous | (previous << side);
        }
        path[0] = {0, 0, width};
        witness[0] = path[0];
    }

    void run() {
        Profile initial;
        initial.append(width, width);
        visit(initial, (Mask(1) << (width - 1)) - 1, 1);
        std::cout << width << " " << best << " " << nodes;
        for (int i = 0; i < witnessSize; ++i) {
            const auto [x, y, side] = witness[i];
            std::cout << " " << x << "," << y << "," << side;
        }
        std::cout << std::endl;
    }

private:
    int width;
    int best;
    int witnessSize = 1;
    Mask nodes = 0;
    std::array<Square, 64> path, witness;
    std::array<Mask, 1 << 16> smallSums;

    // Input bit k-1 represents side length k. Output bit r means that
    // available distinct side lengths can sum to r. Only queries through
    // r=63 are made, so bits discarded on the left are immaterial.
    Mask subsetSums(Mask available, int cap) const {
        Mask sums = smallSums[available & 65535];
        Mask remaining = available & ~Mask(65535);
        while (remaining != 0) {
            int side = std::countr_zero(remaining) + 1;
            if (side > cap) break;
            sums |= sums << side;
            remaining &= remaining - 1;
        }
        return sums;
    }

    void visit(const Profile &profile, Mask available, int depth) {
        ++nodes;
        int floor = std::numeric_limits<int>::max();
        int selected = -1;
        int shortest = 64;
        Mask required = 0;

        for (int i = 0; i < profile.count; ++i) {
            auto [length, height] = profile.runs[i];
            floor = std::min(floor, height);
            if (height > best) continue;
            if (i > 0 && profile.runs[i - 1].height < height) continue;
            if (i + 1 < profile.count && profile.runs[i + 1].height < height) continue;
            required |= Mask(1) << length;
            if (length < shortest) {
                selected = i;
                shortest = length;
            }
        }
        if (floor > best) {
            best = floor;
            std::copy_n(path.begin(), depth, witness.begin());
            witnessSize = depth;
            // Reclassify local valleys for the new improvement target.
            visit(profile, available, depth);
            return;
        }
        if (selected < 0) std::abort(); // A global minimum is a local valley.
        int maximumRequiredWidth = 63 - std::countl_zero(required);
        if (required & ~subsetSums(available, maximumRequiredWidth)) return;

        int left = 0;
        for (int i = 0; i < selected; ++i) left += profile.runs[i].width;
        int bottom = profile.runs[selected].height;
        Mask options = available & ((Mask(1) << shortest) - 1);
        while (options != 0) {
            int side = 64 - std::countl_zero(options);
            Mask sideBit = Mask(1) << (side - 1);
            options ^= sideBit;
            int gap = shortest - side;
            if (gap > 0 && !(subsetSums(available ^ sideBit, gap) & (Mask(1) << gap))) {
                continue;
            }
            Profile next;
            for (int i = 0; i < selected; ++i) {
                next.append(profile.runs[i].width, profile.runs[i].height);
            }
            next.append(side, bottom + side);
            next.append(gap, bottom);
            for (int i = selected + 1; i < profile.count; ++i) {
                next.append(profile.runs[i].width, profile.runs[i].height);
            }
            path[depth] = {left, bottom, side};
            visit(next, available ^ sideBit, depth + 1);
        }
    }
};

int main(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        int width = std::atoi(argv[i]);
        if (width < 1 || width > 63) return 1;
        std::make_unique<Search>(width)->run();
    }
}
