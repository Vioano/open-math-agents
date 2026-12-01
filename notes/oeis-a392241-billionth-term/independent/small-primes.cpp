// Explicit modular window enumeration for largest prime divisor p < ceil(N/64).
#include "candidates.hpp"
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

using std::vector;
using u64 = uint64_t;
constexpr u64 M = (u64(1) << 61) - 1;
inline u64 times(u64 a, u64 b) {
  __uint128_t c = (__uint128_t)a * b;
  u64 s = (u64(c) & M) + u64(c >> 61);
  return s >= M ? s - M : s;
}

struct FactorTable : CandidateSequence {
  vector<uint16_t> largestFactor;
  vector<int> smallPrimes;
  FactorTable(int n, int p, int control = 0)
      : CandidateSequence(n, p, control), largestFactor((n + 1) / 2) {
    for (int i = 3; i <= P; i += 2)
      if (prime(i))
        smallPrimes.push_back(i);
    // The final assignment to each odd n is its largest prime factor, or 65535
    // if larger than P.
    for (int p : smallPrimes) {
      if (p < 32768)
        for (int x = p / 2; x < (int)largestFactor.size(); x += p)
          largestFactor[x] = p;
      else {
        int m = 1;
        for (int x = p / 2; x < (int)largestFactor.size(); x += p, m += 2)
          largestFactor[x] = 32768 + m;
      }
    }
    // Above P, primes themselves were never touched; we mark just their odd
    // composite multiples.
    for (int p = (P + 1) | 1; p <= N / 3; p += 2)
      if (prime(p))
        for (int x = 3 * p / 2; x < (int)largestFactor.size(); x += p)
          largestFactor[x] = 65535;
    printf("N=%d P=%d gap=%d step=%d maxLength=%d\n", N, P, gap, step, full);
    fflush(stdout);
  }
  int factor(int x) const {
    int y = x >> __builtin_ctz(x);
    if (y == 1)
      return 2;
    unsigned q = largestFactor[y / 2];
    if (q == 65535 || q == 0)
      return P + 1;
    return q < 32768 ? (int)q : y / (q - 32768);
  }
};
struct Anchor {
  int center, l, r;
};
struct Record {
  int start, len;
  mpz_class product;
};
struct SmallPrimeVerifier {
  FactorTable &source;
  vector<uint64_t> residues, repeated;
  vector<Anchor> anchors;
  vector<u64> left, right;
  vector<int> starts;
  uint64_t groups = 0, windows = 0, positions = 0, dups = 0;
  size_t largestGroup = 0;
  SmallPrimeVerifier(FactorTable &z)
      : source(z), left(z.full + 1), right(z.full + 1), starts(z.full + 1) {}
  Anchor bounds(int p, int x, int K) {
    int l = 0, r = 0;
    for (int v = x; l < K - 1;) {
      v = source.prev(v);
      if (v < 2 || source.factor(v) >= p)
        break;
      l++;
    }
    for (int v = x; r < K - 1;) {
      v = source.next(v);
      if (v > source.N || source.factor(v) > p)
        break;
      r++;
    }
    return {x, l, r};
  }
  mpz_class exact(int x, int len) {
    mpz_class v = 1;
    for (int i = 0; i < len; i++) {
      v *= x;
      if (i + 1 < len)
        x = source.next(x);
    }
    return v;
  }
  template <class Emit> void enumerate(Anchor c, int minLen, int K, Emit emit) {
    int x = c.center;
    left[0] = x;
    starts[0] = x;
    for (int i = 1; i <= c.l; i++) {
      x = source.prev(x);
      starts[i] = x;
      left[i] = times(left[i - 1], x);
    }
    x = c.center;
    right[0] = 1;
    for (int i = 1; i <= c.r; i++) {
      x = source.next(x);
      right[i] = times(right[i - 1], x);
    }
    for (int i = 0; i <= c.l; i++)
      for (int j = std::max(0, minLen - i - 1), e = std::min(c.r, K - 1 - i);
           j <= e; j++)
        emit(times(left[i], right[j]), starts[i], i + j + 1);
  }
  void group(int p) {
    anchors.clear();
    int longest = 0;
    for (int x = 2 * p; x <= source.N; x += p) {
      if (source.bad(x) || source.factor(x) != p)
        continue;
      auto a = bounds(p, x, source.gap);
      if (a.l + a.r) {
        anchors.push_back(a);
        longest = std::max(longest, std::min(source.gap, a.l + a.r + 1));
      }
    }
    if (longest < 2)
      return;
    // If the centre p is present in an earlier block it cannot be in a later
    // block. All its factors are at least p-fullLength*step. Also the product
    // of m factors is at least (m+1)!.
    int K = std::min(source.full, (32 - __builtin_clz(source.N)) * longest);
    if (int low = p - source.full * source.step; low >= 2)
      K = std::min(K, ((32 - __builtin_clz(source.N)) * longest) /
                          (31 - __builtin_clz(low)));
    auto a = bounds(p, p, K);
    if (a.l + a.r >= 2)
      anchors.push_back(a);
    if (anchors.size() < 2)
      return;
    positions += anchors.size();
    groups++;
    residues.clear();
    for (auto c : anchors)
      enumerate(c, c.center == p ? 3 : 2, c.center == p ? K : source.gap,
                [&](u64 h, int, int) { residues.push_back(h); });
    windows += residues.size();
    largestGroup = std::max(largestGroup, residues.size());
    std::sort(residues.begin(), residues.end());
    repeated.clear();
    for (size_t k = 1; k < residues.size(); k++)
      if (residues[k - 1] == residues[k] &&
          (repeated.empty() || repeated.back() != residues[k]))
        repeated.push_back(residues[k]);
    if (repeated.empty())
      return;
    dups += repeated.size();
    vector<vector<Record>> sets(repeated.size());
    for (auto c : anchors)
      enumerate(c, c.center == p ? 3 : 2, c.center == p ? K : source.gap,
                [&](u64 h, int start, int len) {
                  auto it =
                      std::lower_bound(repeated.begin(), repeated.end(), h);
                  if (it == repeated.end() || *it != h)
                    return;
                  auto &bucket = sets[it - repeated.begin()];
                  auto prod = exact(start, len);
                  for (auto &q : bucket)
                    if (q.product == prod) {
                      printf("DUPLICATE p=%d starts=%d,%d lens=%d,%d\n", p,
                             start, q.start, len, q.len);
                      exit(2);
                    }
                  bucket.push_back({start, len, prod});
                });
  }
  void run(int lo, int hi) {
    if (lo <= 2)
      group(2);
    for (int p : source.smallPrimes)
      if (p >= lo && p <= hi)
        group(p);
    printf("p=[%d,%d] groups=%llu anchors=%llu raw residue windows=%llu peak "
           "group=%zu repeated residues=%llu exact aliases=0\n",
           lo, hi, (unsigned long long)groups, (unsigned long long)positions,
           (unsigned long long)windows, largestGroup, (unsigned long long)dups);
  }
};
int main(int argc, char **argv) {
  int n, control = 0;
  if (argc == 3 && std::strcmp(argv[1], "--reinsert") == 0) {
    for (int k : specialOmissions)
      if (std::to_string(k) == argv[2])
        control = k;
    if (!control) {
      std::fprintf(stderr, "Choose 16, 352 or 715 for this check.\n");
      return 1;
    }
    n = 100000;
  } else
    n = readLimit(argc, argv);
  int maxP = (n + splitDivisor - 1) / splitDivisor - 1;
  FactorTable source(n, maxP, control);
  SmallPrimeVerifier(source).run(2, maxP);
  if (control) {
    std::fprintf(stderr, "The expected duplicate was not detected.\n");
    return 1;
  }
}
