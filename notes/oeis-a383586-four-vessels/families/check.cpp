// Piecewise-affine search for a legal emptying of (a,b,c,S-a-b-c).
// Usage: check first_sum depth triples.tsv uncovered.tsv
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using Integer = std::int64_t;

struct Interval {
    Integer first, last;
};

struct Affine {
    Integer slope, constant;
};

using State = std::array<Affine, 4>;
constexpr Integer infinity = std::numeric_limits<Integer>::max();

Integer floor_div(Integer a, Integer positive_b) {
    return a / positive_b - (a % positive_b < 0);
}

Interval nonnegative(Affine f, Interval r) {
    if (f.slope > 0) r.first = std::max(r.first, -floor_div(f.constant, f.slope));
    if (f.slope < 0) r.last = std::min(r.last, floor_div(f.constant, -f.slope));
    if (f.slope == 0 && f.constant < 0) return {1, 0};
    return r;
}

Affine difference(Affine a, Affine b) {
    return {a.slope - b.slope, a.constant - b.constant};
}

void reachable(const State& v, Interval r, int moves, std::vector<Interval>& bad) {
    // At a positive state the last pour must be between two equal vessels.
    for (unsigned i = 0; i < 4; ++i) {
        for (unsigned j = 0; j < i; ++j) {
            const auto f = difference(v[i], v[j]);
            if (f.slope == 0) {
                if (f.constant == 0) {
                    bad.push_back(r);
                    return;
                }
            } else if (f.constant % f.slope == 0) {
                const auto root = -f.constant / f.slope;
                if (r.first <= root && root <= r.last) bad.push_back({root, root});
            }
        }
    }
    if (moves == 1) return;
    for (unsigned i = 0; i < 4; ++i) {
        for (unsigned j = 0; j < 4; ++j) {
            if (i == j) continue;
            const auto change = difference(v[j], v[i]);
            const auto allowed = nonnegative(change, r);
            if (allowed.first > allowed.last) continue;
            State next = v;
            next[i] = {2*v[i].slope, 2*v[i].constant};
            next[j] = change;
            reachable(next, allowed, moves-1, bad);
        }
    }
}

std::vector<Interval> coalesce(std::vector<Interval>& intervals) {
    std::sort(intervals.begin(), intervals.end(), [](Interval a, Interval b) {
        return a.first < b.first || (a.first == b.first && a.last < b.last);
    });
    std::vector<Interval> result;
    for (auto r : intervals) {
        if (result.empty() || r.first - 1 > result.back().last) result.push_back(r);
        else result.back().last = std::max(result.back().last, r.last);
    }
    return result;
}

std::vector<Interval> intersection(const std::vector<Interval>& a, const std::vector<Interval>& b) {
    std::vector<Interval> result;
    std::size_t i = 0, j = 0;
    while (i < a.size() && j < b.size()) {
        Interval common{std::max(a[i].first,b[j].first), std::min(a[i].last,b[j].last)};
        if (common.first <= common.last) result.push_back(common);
        if (a[i].last < b[j].last) ++i;
        else ++j;
    }
    return result;
}

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    const Integer first = std::stoll(argv[1]);
    const int depth = std::stoi(argv[2]);
    std::ifstream triples(argv[3]);
    std::ofstream report(argv[4]);
    if (!triples || !report || first < 1 || depth < 1 || depth > 10) return 2;
    std::vector<Interval> remaining{{first, infinity}};
    Integer a,b,c;
    unsigned count = 0;
    while (!remaining.empty() && triples >> a >> b >> c) {
        if (std::min({a,b,c}) < 1 || std::max({a,b,c}) > 1000000) return 2;
        const Integer sum = a+b+c;
        if (sum >= first) return 2;
        // Above cutoff all possible comparisons have constant sign. The proof
        // of the coefficient bound and of this extension is in README.md.
        const Integer cutoff = ((Integer{1} << depth) + 1)*sum + 1;
        const Integer low = remaining.front().first, high = remaining.back().last;
        const Integer start = std::min(low, cutoff), stop = std::min(high, cutoff);
        State state{{{0,a},{0,b},{0,c},{1,-sum}}};
        std::vector<Interval> hits;
        reachable(state, {start,stop}, depth, hits);
        auto bad = coalesce(hits);
        if (!bad.empty() && bad.back().last == cutoff) bad.back().last = infinity;
        remaining = intersection(remaining, bad);
        ++count;
    }
    if (!count || (!remaining.empty() && (!triples.eof() || triples.bad()))) return 2;
    for (auto r : remaining) report << r.first << ' ' << r.last << '\n';
    std::cout << "families " << count << " remaining intervals " << remaining.size() << " maximum ";
    if (remaining.empty()) std::cout << "none\n";
    else if (remaining.back().last == infinity) std::cout << "unbounded\n";
    else std::cout << remaining.back().last << '\n';
    return report ? 0 : 2;
}
