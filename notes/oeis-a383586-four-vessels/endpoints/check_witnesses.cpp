#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using Q = std::array<int, 4>;

uint64_t key(Q q) {
  std::sort(q.begin(), q.end());
  return uint64_t(q[0]) | (uint64_t(q[1]) << 15) | (uint64_t(q[2]) << 30);
}
Q unpack(uint64_t q, int s) {
  int a = q & 32767, b = (q >> 15) & 32767, c = q >> 30;
  return {a, b, c, s - a - b - c};
}
int witnessed(Q start, int target) {
  int s = start[0] + start[1] + start[2] + start[3];
  std::unordered_set<uint64_t> visited{key(start)};
  std::vector<uint64_t> level{key(start)};
  for (int d = 0; d <= target; d++) {
    std::vector<uint64_t> next;
    for (uint64_t v : level) {
      Q a = unpack(v, s);
      if (!a[0])
        return d;
      if (d == target)
        continue;
      for (int i = 0; i < 4; i++)
        for (int j = i + 1; j < 4; j++) {
          Q b = a;
          b[j] -= a[i];
          b[i] *= 2;
          auto w = key(b);
          if (visited.insert(w).second)
            next.push_back(w);
        }
    }
    level.swap(next);
  }
  return -1;
}
int main() {
  Q candidates[] = {{0, 1, 1, 1},
                    {2, 2, 2, 3},
                    {3, 4, 5, 7},
                    {8, 9, 10, 12},
                    {19, 20, 22, 25},
                    {47, 48, 52, 57},
                    {109, 112, 113, 138},
                    {278, 282, 301, 319},
                    {676, 680, 699, 821},
                    {1636, 1695, 1768, 1781},
                    {4079, 4242, 4259, 4916}};
  for (int d = 0; d <= 10; d++) {
    auto q = candidates[d];
    int got = witnessed(q, d);
    printf("(%d,%d,%d,%d) S=%d exact=%d expected=%d\n", q[0], q[1], q[2], q[3],
           q[0] + q[1] + q[2] + q[3], got, d);
    fflush(stdout);
    if (got != d)
      return 1;
  }
}
