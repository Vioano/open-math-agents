#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <string>
#include <vector>

// Reverse BFS on unordered quadruples. The GPU verifier stores two bitmaps;
// this deliberately simpler reference stores the exact distance in one byte.
using Quad = std::array<unsigned, 4>;
constexpr uint8_t unseen = std::numeric_limits<uint8_t>::max();

int main(int argc, char **argv) {
  if (argc != 3) {
    std::fprintf(stderr, "usage: cpu-reference SUM EXPECTED_DIAMETER\n");
    return 2;
  }
  const unsigned sum = std::stoul(argv[1]);
  const unsigned expected = std::stoul(argv[2]);
  if (sum > 32767 || expected >= unseen)
    return 2;

  std::vector<std::vector<uint64_t>> rows;
  uint64_t states = 0;
  for (unsigned a = 0; 4 * a <= sum; ++a) {
    rows.emplace_back();
    for (unsigned b = a; a + 3 * b <= sum; ++b) {
      rows.back().push_back(states);
      states += (sum - a - b) / 2 - b + 1;
    }
  }
  const auto rank = [&](Quad q) {
    std::sort(q.begin(), q.end());
    return rows[q[0]][q[1] - q[0]] + q[2] - q[1];
  };
  std::vector<uint8_t> depth(states, unseen);
  uint64_t reached = 0;
  for (unsigned b = 0; 3 * b <= sum; ++b)
    for (unsigned c = b; 2 * c + b <= sum; ++c) {
      depth[rank({0, b, c, sum - b - c})] = 0;
      ++reached;
    }
  std::printf("S=%u depth=0 reached=%llu total=%llu\n", sum,
              (unsigned long long)reached, (unsigned long long)states);
  if ((reached == states) != (expected == 0))
    return 1;
  for (unsigned d = 1; d <= expected; ++d) {
    uint64_t index = 0;
    for (unsigned a = 0; 4 * a <= sum; ++a)
      for (unsigned b = a; a + 3 * b <= sum; ++b)
        for (unsigned c = b; 2 * c + a + b <= sum; ++c, ++index) {
          if (depth[index] != d - 1)
            continue;
          const Quad q = {a, b, c, sum - a - b - c};
          for (unsigned i = 0; i < 4; ++i) {
            if (q[i] % 2 || q[i] == 0)
              continue;
            for (unsigned j = 0; j < 4; ++j) {
              if (j == i)
                continue;
              Quad pred = q;
              pred[i] /= 2;
              pred[j] += pred[i];
              auto &v = depth[rank(pred)];
              if (v == unseen) {
                v = d;
                ++reached;
              }
            }
          }
        }
    std::printf("S=%u depth=%u reached=%llu total=%llu\n", sum, d,
                (unsigned long long)reached, (unsigned long long)states);
    if ((reached == states) != (expected == d))
      return 1;
  }
  return 0;
}
