// Enumerate square stacks by filling the left end of a lowest plateau.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <charconv>
#include <vector>

struct Square {
    int x, y, side;
};

class SkylineSearch {
public:
    explicit SkylineSearch(int strip_width) : width(strip_width) {
        heights.fill(width);
        stack.push_back({0, 0, width});
    }

    void solve() {
        visit(std::uint64_t{1} << width);
        std::cout << width << ' ' << best << ' ' << calls;
        for (const auto square : witness) {
            std::cout << ' ' << square.x << ',' << square.y << ',' << square.side;
        }
        std::cout << std::endl;
    }

private:
    int width, best = 0;
    std::uint64_t calls = 0;
    std::array<int, 63> heights{};
    std::vector<Square> stack, witness;

    void visit(std::uint64_t used) {
        ++calls;
        const int floor = *std::min_element(heights.begin(), heights.begin() + width);
        if (floor > best) {
            best = floor;
            witness = stack;
        }

        // Any extension raising the minimum must tile every lowest plateau.
        // Choose the narrowest to reduce branching and the leftmost to break ties.
        int left = 0, length = width + 1;
        for (int i = 0; i < width;) {
            if (heights[i] != floor) {
                ++i;
                continue;
            }
            int end = i + 1;
            while (end < width && heights[end] == floor) {
                ++end;
            }
            if (end - i < length) {
                left = i;
                length = end - i;
            }
            i = end;
        }
        for (int side = length; side >= 1; --side) {
            const auto bit = std::uint64_t{1} << side;
            if (used & bit) continue;
            for (int x = left; x < left + side; ++x) heights[x] += side;
            stack.push_back({left, floor, side});
            visit(used | bit);
            stack.pop_back();
            for (int x = left; x < left + side; ++x) heights[x] -= side;
        }
    }
};

int main(int argc, char** argv) {
    if (argc == 1) {
        std::cerr << "Usage: skyline WIDTH [WIDTH ...] (integers from 1 to 63)\n";
        return 1;
    }
    for (int i = 1; i < argc; ++i) {
        const std::string_view arg(argv[i]);
        int width = 0;
        const auto end = arg.data() + arg.size();
        const auto parsed = std::from_chars(arg.data(), end, width);
        if (parsed.ec != std::errc{} || parsed.ptr != end || width < 1 || width > 63) {
            std::cerr << "Invalid width: " << arg << '\n';
            return 1;
        }
        SkylineSearch(width).solve();
    }
}
