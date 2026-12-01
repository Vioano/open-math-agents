// Exact exclusion for largest prime divisor p >= ceil(N/64).
#include "candidates.hpp"
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using std::vector;
using i64 = int64_t;

struct LengthClass {
  int a, b, len, d, lo, hi;
};
struct LargePrimeVerifier : CandidateSequence {
  int T = splitDivisor, U = 0, missLocal = 0;
  vector<int> largePrimes;
  vector<vector<mpz_class>> powers;
  vector<LengthClass> tasks;
  i64 primeWindows = 0, eligibleWindows = 0, windows = 0, residueTies = 0;
  explicit LargePrimeVerifier(int n)
      : CandidateSequence(n, (n + splitDivisor - 1) / splitDivisor) {
    for (int i = P | 1; i <= N / 2; i += 2)
      if (prime(i))
        largePrimes.push_back(i);
    mpz_class z;
    mpz_ui_pow_ui(z.get_mpz_t(), N, gap);
    int min = P - full * step;
    if (min < 2) {
      fprintf(stderr, "ceilings unsuitable, raise N or lower T\n");
      exit(1);
    }
    mpz_class mul = 1;
    for (int k = 1; mul <= z; k++) {
      mul *= min;
      if (mul <= z)
        U = k;
    }
    size_t j = 0;
    for (size_t i = 0; i < omissions.size(); i++)
      if (omissions[i] >= P - step * full) {
        while (omissions[i] - omissions[j] > step * U)
          j++;
        missLocal = std::max(missLocal, int(i - j + 1));
      }
    int m = U + 3;
    powers.resize(T + 1);
    for (int a = 1; a <= T; a++) {
      powers[a].resize(m);
      powers[a][0] = 1;
      for (int k = 1; k < m; k++)
        powers[a][k] = powers[a][k - 1] * a;
    }
    printf("N=%d P=%d B=%d primegap=%d maxLength=%d maxHighLength=%d "
           "omissionsPerWindow=%d primes=%zu\n",
           N, P, T, gap, full, U, missLocal, largePrimes.size());
  }
  static constexpr uint64_t MOD = 2147483647;
  struct Captures {
    vector<uint32_t> vals;
    vector<int> starts;
  };
  bool fills(int p, int n, int len, int &l, int &r) const {
    l = r = 0;
    for (int x = n; l < len - 1;) {
      x = prev(x);
      if (x < 2 || (x > p && prime(x)))
        break;
      l++;
    }
    for (int x = n; r < len - 1;) {
      x = next(x);
      if (x > N || (x > p && prime(x)))
        break;
      r++;
    }
    return l + r >= len - 1;
  }
  Captures residues(int n, int len, int l, int r) const {
    int lo = std::max(0, len - 1 - r), hi = std::min(l, len - 1);
    vector<uint32_t> left(hi + 1), right(len - lo);
    Captures result;
    result.vals.resize(hi - lo + 1);
    result.starts.resize(hi - lo + 1);
    left[0] = n;
    right[0] = 1;
    int x = n;
    for (int j = 1; j <= hi; j++) {
      x = prev(x);
      left[j] = ((uint64_t)left[j - 1] * x) % MOD;
    }
    for (int j = hi; j >= lo; j--) {
      result.starts[j - lo] = x;
      x = next(x);
    }
    x = n;
    for (int j = 1; j < len - lo; j++) {
      x = next(x);
      right[j] = ((uint64_t)right[j - 1] * x) % MOD;
    }
    for (int j = lo; j <= hi; j++)
      result.vals[j - lo] = ((uint64_t)left[j] * right[len - 1 - j]) % MOD;
    return result;
  }
  mpz_class product(int start, int len) const {
    mpz_class result = 1;
    int x = start;
    for (int i = 0; i < len; i++) {
      result *= x;
      if (i + 1 < len)
        x = next(x);
    }
    return result;
  }
  void check() {
    for (auto job : tasks) {
      auto [a, b, v, d, lo, hi] = job;
      auto it = lower_bound(largePrimes.begin(), largePrimes.end(), lo);
      for (; it != largePrimes.end() && *it <= hi; ++it) {
        int p = *it, A = a * p, B = b * p, la, ra, lb, rb;
        if (bad(A) || bad(B) || !fills(p, B, v, lb, rb) ||
            !fills(p, A, v + d, la, ra))
          continue;
        eligibleWindows++;
        auto yy = residues(B, v, lb, rb), xx = residues(A, v + d, la, ra);
        windows += xx.vals.size() * yy.vals.size();
        for (size_t i = 0; i < xx.vals.size(); i++)
          for (size_t j = 0; j < yy.vals.size(); j++)
            if (xx.vals[i] == yy.vals[j]) {
              residueTies++;
              if (product(xx.starts[i], v + d) == product(yy.starts[j], v)) {
                printf("COLLISION p=%d x=%d len=%d y=%d len=%d\n", p,
                       xx.starts[i], v + d, yy.starts[j], v);
                exit(2);
              }
            }
      }
    }
    printf("eligible prime windows=%lld interval pairs=%lld residue "
           "matches=%lld exact equalities=0\n",
           (long long)eligibleWindows, (long long)windows,
           (long long)residueTies);
  }
  static mpz_class powz(int a, int n) {
    mpz_class x;
    mpz_ui_pow_ui(x.get_mpz_t(), a, n);
    return x;
  }
  int floorRoot(int a, int b, int u, int v, int d) const {
    // floor((B^v/A^u)^(1/d)) equals the integer d-th root of the truncated
    // quotient.
    mpz_class quotient = powers[b][v] / powers[a][u], root;
    mpz_root(root.get_mpz_t(), quotient.get_mpz_t(), d);
    return root.get_ui();
  }
  void makeTasks() {
    for (int b = 2; b <= T; b++)
      for (int a = 1; a < b; a++)
        for (int d = 1; d + 2 <= U; d++) {
          int vmax = std::min(gap, U - d);
          if (vmax < 2)
            continue;
          int small = P, large = N / b;
          if (large < small)
            continue;
          // The product equality puts p within twice this perturbation bound of
          // the exact root.
          auto ex = [&](int v) -> int {
            i64 u = v + d, wa = u - 1 + missLocal, wb = v - 1 + missLocal;
            i64 term = (u * wa * b + v * wb * a + a * b * d - 1) / (a * b * d);
            if (P < 2 * (std::max(wa, wb) + term)) {
              fprintf(stderr, "relative range proof fails\n");
              exit(1);
            }
            return 2 * term + 2;
          };
          int maxE = ex(vmax);
          auto x = powz(std::max(0, small - maxE), d),
               y = powz(large + maxE + 1, d);
          // Both ratios grow with v. Locate all roots that could meet this p
          // range.
          int low = 2, hi = vmax + 1;
          while (low < hi) {
            int mid = (low + hi) / 2;
            if (powers[b][mid] >= powers[a][mid + d] * x)
              hi = mid;
            else
              low = mid + 1;
          }
          for (int v = low; v <= vmax && powers[b][v] <= powers[a][v + d] * y;
               v++) {
            int e = ex(v), p = floorRoot(a, b, v + d, v, d);
            int l = std::max(small, p - e), r = std::min(large, p + e + 1);
            if (l > r)
              continue;
            tasks.push_back({a, b, v, d, l, r});
            auto first = lower_bound(largePrimes.begin(), largePrimes.end(), l),
                 last = upper_bound(first, largePrimes.end(), r);
            primeWindows += last - first;
          }
        }
    printf("length classes=%zu prime windows=%lld\n", tasks.size(),
           (long long)primeWindows);
    fflush(stdout);
  }
};
int main(int argc, char **argv) {
  LargePrimeVerifier checker(readLimit(argc, argv));
  checker.makeTasks();
  checker.check();
}
