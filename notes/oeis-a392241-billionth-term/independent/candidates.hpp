#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <gmpxx.h>
#include <vector>

inline constexpr int fullLimit = 1000032642;
inline constexpr int splitDivisor = 64;
inline constexpr std::array<int, 3> specialOmissions{16, 352, 715};

struct CandidateSequence {
  int N, P, gap = 0, step = 0, full = 0;
  std::vector<uint8_t> compositeOdds, omittedBits;
  std::vector<int> omissions;

  CandidateSequence(int limit, int primeCutoff, int reinsert = 0)
      : N(limit), P(primeCutoff), compositeOdds((N + 16) / 16),
        omittedBits((N + 8) / 8) {
    // The least member is 2. Mark products of accepted blocks of length at
    // least two.
    for (int x : specialOmissions)
      if (x <= N && x != reinsert)
        mark(x);
    std::vector<int> prefix;
    for (int x = 2; x <= N; ++x) {
      if (bad(x))
        continue;
      if (!prefix.empty() && static_cast<int64_t>(prefix.back()) * x > N)
        break;
      int64_t product = x;
      for (auto it = prefix.rbegin(); it != prefix.rend(); ++it) {
        product *= *it;
        if (product > N)
          break;
        mark(static_cast<int>(product));
      }
      prefix.push_back(x);
    }

    int last = 2;
    for (int x = 2; x <= N; ++x) {
      if (bad(x))
        omissions.push_back(x);
      else {
        step = std::max(step, x - last);
        last = x;
      }
    }
    const std::array<int, 3> expectedValues{10003376, 100010472, fullLimit};
    const std::array<int, 3> expectedRanks{10000000, 100000000, 1000000000};
    for (std::size_t i = 0; i < expectedValues.size(); ++i) {
      int x = expectedValues[i];
      if (x > N)
        continue;
      auto omitted = std::upper_bound(omissions.begin(), omissions.end(), x) -
                     omissions.begin();
      int64_t rank = x - 1 - omitted;
      if (bad(x) || rank != expectedRanks[i]) {
        std::fprintf(stderr, "Wrong candidate or rank at %d\n", x);
        std::exit(1);
      }
      std::printf("ACCEPT %d rank=%lld\n", x, static_cast<long long>(rank));
    }

    // Eratosthenes on odd integers. gap counts composites strictly between
    // primes.
    for (int p = 3; static_cast<int64_t>(p) * p <= N; p += 2)
      if (prime(p))
        for (int j = p * p; j <= N; j += 2 * p)
          compositeOdds[j / 16] |= 1 << ((j / 2) % 8);
    last = 2;
    for (int p = 3; p <= N; p += 2) {
      if (!prime(p))
        continue;
      gap = std::max(gap, p - last - 1);
      last = p;
    }
    gap = std::max(gap, N - last);

    // (m+1)! is the smallest product of m distinct integers >= 2.
    mpz_class largestPossible, factorial = 1;
    mpz_ui_pow_ui(largestPossible.get_mpz_t(), N, gap);
    for (int i = 1; factorial <= largestPossible; ++i) {
      factorial *= i + 1;
      if (factorial <= largestPossible)
        full = i;
    }
  }
  bool prime(int x) const {
    return x == 2 ||
           (x >= 3 && x % 2 && !(compositeOdds[x / 16] & (1 << ((x / 2) % 8))));
  }
  bool bad(int x) const { return (omittedBits[x / 8] >> (x % 8)) & 1; }
  void mark(int x) { omittedBits[x / 8] |= 1 << (x % 8); }
  int prev(int x) const {
    do {
      --x;
    } while (x >= 2 && bad(x));
    return x;
  }
  int next(int x) const {
    do {
      ++x;
    } while (x <= N && bad(x));
    return x;
  }
};

inline int readLimit(int argc, char **argv) {
  if (argc == 1)
    return fullLimit;
  if (argc == 2) {
    for (int n : {10003376, 100010472, fullLimit}) {
      char decimal[16];
      std::snprintf(decimal, sizeof decimal, "%d", n);
      if (std::strcmp(decimal, argv[1]) == 0)
        return n;
    }
  }
  std::fprintf(stderr, "usage: %s [10003376|100010472|1000032642]\n", argv[0]);
  std::exit(1);
}
