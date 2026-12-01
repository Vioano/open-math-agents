// Verify all three OEIS A392241 predictions up to the supplied limit.
// Requires C++20, GMP and an unsigned 128-bit integer type.
#include <algorithm>
#include <array>
#include <stdexcept>
#include <string>

#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <gmpxx.h>
#include <utility>
#include <vector>

using namespace std;
using Word = uint64_t;
struct ProductBand {
  Word lower, upper;
  int centre, length, minLeft, maxLeft;
};
struct ProductVerifier {
  int limit, maxPrimeFreeRun = 0, maxStep = 0, maxLength = 0;
  vector<uint8_t> missing;
  vector<uint16_t> primeFactorData;
  vector<int> omitted;
  vector<Word> lowerLogTable, upperLogTable;
  vector<ProductBand> bands;
  vector<Word> leftUpper, rightUpper, leftLower, rightLower;
  Word centreCount = 0, bandCount = 0, overlaps = 0, hashChecks = 0, equalHashes = 0;
  explicit ProductVerifier(int n)
      : limit(n), missing((n + 8) / 8), primeFactorData((n + 1) / 2), lowerLogTable(65537),
        upperLogTable(65537) {
    for (int x : {16, 352, 715})
      markOmitted(x);
    vector<int> history;
    // Every ordinary rejection is itself a product of at least two previously
    // accepted consecutive values. Mark these products before their turn.
    for (int x = 2; x <= limit && (uint64_t)(x / 2) * (x / 2) <= limit; x++) {
      if (isOmitted(x))
        continue;
      Word product = x;
      for (auto it = history.rbegin(); it != history.rend(); it++) {
        product *= *it;
        if (product > limit)
          break;
        markOmitted((int)product);
      }
      history.push_back(x);
    }
    if ((Word)history.back() * history.back() <= limit)
      throw logic_error("singleton source horizon is too short");
    verifyExceptionalOmissions();
    int last = 1;
    for (int n = 2; n <= limit; n++) {
      if (isOmitted(n))
        omitted.push_back(n);
      else {
        maxStep = max(maxStep, n - last);
        last = n;
      }
    }
    // First mark composite odd numbers with their smallest prime divisor. In the
    // ascending pass, replace that divisor by the largest prime factor.
    for (int p = 3; p * (int64_t)p <= limit; p += 2)
      if (!primeFactorData[p / 2])
        for (int j = p * p / 2; j < (int)primeFactorData.size(); j += p)
          if (!primeFactorData[j])
            primeFactorData[j] = p;
    int lastPrime = 2;
    for (int x = 3; x <= limit; x += 2) {
      int q = primeFactorData[x / 2];
      if (!q) {
        q = x;
        maxPrimeFreeRun = max(maxPrimeFreeRun, x - lastPrime - 1);
        lastPrime = x;
      } else
        q = largestPrimeFactor(x / q);
      primeFactorData[x / 2] = q < 32768 ? q : (32768 + x / q);
    }
    maxPrimeFreeRun = max(maxPrimeFreeRun, limit - lastPrime);
    mpz_class largest;
    mpz_ui_pow_ui(largest.get_mpz_t(), limit, maxPrimeFreeRun);
    mpz_class fac = 1;
    for (int len = 1; fac <= largest; len++) {
      fac *= len + 1;
      if (fac <= largest)
        maxLength = len;
    }
    const auto cap = maxLength + 2;
    leftUpper.resize(cap);
    rightUpper.resize(cap);
    leftLower.resize(cap);
    rightLower.resize(cap);
    // After j squarings, t^(2^j) is bounded below by
    // 2^lowerBits * low/scale and above by 2^upperBits * up/scale, with 1 <= low/scale
    // and up/scale <= 2. All mantissa operations round outwards.
    const Word scale = Word(1) << 60;
    for (int i = 0; i < 65536; i++) {
      Word low = Word(65536 + i) << 44, up = low, lowerBits = 0, upperBits = 0;
      for (int j = 0; j < 32; j++) {
        low = (Word)((__uint128_t(low) * low) >> 60);
        up = (Word)((__uint128_t(up) * up + scale - 1) >> 60);
        lowerBits *= 2;
        upperBits *= 2;
        if (low >= 2 * scale) {
          low /= 2;
          lowerBits++;
        }
        if (up >= 2 * scale) {
          up = (up + 1) / 2;
          upperBits++;
        }
      }
      lowerLogTable[i] = lowerBits;
      upperLogTable[i] = upperBits + 1;
    }
    lowerLogTable[65536] = upperLogTable[65536] = Word(1) << 32;
    printf("limit %d omissions %zu maxstep %d maxgap %d maxlen %d\n", limit, omitted.size(),
           maxStep, maxPrimeFreeRun, maxLength);
    for (auto [target, rank] : array<pair<int, int>, 3>{
             {{10003376, 10000000}, {100010472, 100000000}, {1000032642, 1000000000}}}) {
      if (target > limit)
        continue;
      auto actual =
          target - 1 - (upper_bound(omitted.begin(), omitted.end(), target) - omitted.begin());
      if (isOmitted(target) || actual != rank)
        throw logic_error("record membership or rank mismatch");
      printf("accepted %d at rank %d\n", target, rank);
    }
    fflush(stdout);
  }
  // The omitted value is appended temporarily to the current prefix. All
  // intervening accepted values in both closed ranges are included.
  void verifyExceptionalOmissions() const {
    for (auto [a, b, c, x] :
         array<array<int, 4>, 3>{{{3, 8, 14, 16}, {3, 13, 350, 352}, {11, 17, 714, 715}}}) {
      if (isOmitted(a) || isOmitted(b) || isOmitted(c) || !isOmitted(x))
        throw logic_error("exception endpoint mismatch");
      mpz_class previous = 1, attempted = x;
      for (int k = a; k <= b; k++)
        if (!isOmitted(k))
          previous *= k;
      for (int k = c; k < x; k++)
        if (!isOmitted(k))
          attempted *= k;
      if (previous != attempted)
        throw logic_error("exceptional omission has no witness");
    }
  }
  void markOmitted(int x) { missing[x / 8] |= 1 << (x % 8); }
  bool isOmitted(int x) const { return missing[x / 8] >> (x % 8) & 1; }
  int largestPrimeFactor(int x) const {
    int u = x >> __builtin_ctz(x);
    if (u == 1)
      return 2;
    int c = primeFactorData[u / 2];
    return c < 32768 ? c : u / (c - 32768);
  }
  int previousAccepted(int x) const {
    do {
      --x;
    } while (x >= 2 && isOmitted(x));
    return x;
  }
  int nextAccepted(int x) const {
    do {
      ++x;
    } while (x <= limit && isOmitted(x));
    return x;
  }
  void logBounds(int x, Word &lower, Word &upper) const {
    int e = 31 - __builtin_clz(x);
    unsigned y = e >= 16 ? (unsigned)x >> (e - 16) : (unsigned)x << (16 - e);
    int j = y - 65536;
    lower = ((Word)e << 32) + lowerLogTable[j];
    upper = ((Word)e << 32) + upperLogTable[j + 1];
  }
  void addCentreBands(int p, int x, Word stop) {
    int l = 0, r = 0, v = x;
    Word a, b, c, d;
    logBounds(x, c, d);
    // A segment is assigned to its leftmost occurrence of the largest prime
    // factor. Equal factors may occur to its right.
    while (l + 1 < maxLength && (v = previousAccepted(v)) >= 2 &&
           (x == p || largestPrimeFactor(v) < p)) {
      logBounds(v, a, b);
      l++;
      leftLower[l] = leftLower[l - 1] + a;
      leftUpper[l] = leftUpper[l - 1] + b;
      if (leftLower[l] + c > stop) {
        l--;
        break;
      }
    }
    v = x;
    while (r + 1 < maxLength && (v = nextAccepted(v)) <= limit && largestPrimeFactor(v) <= p) {
      logBounds(v, a, b);
      r++;
      rightLower[r] = rightLower[r - 1] + a;
      rightUpper[r] = rightUpper[r - 1] + b;
      if (rightLower[r] + c > stop) {
        r--;
        break;
      }
    }
    if (l + r < 1)
      return;
    ++centreCount;
    int L = min(l + r + 1, maxLength);
    for (int n = (x == p ? 3 : 2); n <= L; n++) {
      // Among length-n windows through this centre, their products increase
      // strictly with the starting position.
      int minLeft = max(0, n - 1 - r), maxLeft = min(l, n - 1);
      Word lower = leftLower[maxLeft] + c + rightLower[n - 1 - maxLeft],
           upper = leftUpper[minLeft] + d + rightUpper[n - 1 - minLeft];
      if (lower > stop)
        break;
      bands.push_back(ProductBand{lower, upper, x, n, minLeft, maxLeft});
    }
  }
  // Multiplicative fingerprint modulo 2^64: map 2 to a fixed odd residue,
  // and retain the odd part. Equal products always have equal fingerprints.
  static Word factorFingerprint(int x) {
    constexpr Word w = 0x9e3779b97f4a7c15ULL;
    static const array<Word, 32> ws = []() {
      array<Word, 32> a{};
      a[0] = 1;
      for (int i = 1; i < 32; i++)
        a[i] = a[i - 1] * w;
      return a;
    }();
    int z = __builtin_ctz(x);
    return (x >> z) * ws[z];
  }
  vector<pair<Word, int>> windowFingerprints(const ProductBand &b) {
    vector<pair<Word, int>> win;
    win.reserve(b.maxLeft - b.minLeft + 1);
    int start = b.centre;
    for (int j = 0; j < b.maxLeft; j++)
      start = previousAccepted(start);
    for (int a = b.maxLeft; a >= b.minLeft; a--) {
      int w = start;
      Word h = 1;
      for (int j = 0; j < b.length; j++) {
        h *= factorFingerprint(w);
        if (j + 1 < b.length)
          w = nextAccepted(w);
      }
      win.emplace_back(h, start);
      start = nextAccepted(start);
    }
    return win;
  }
  mpz_class exactProduct(int start, int len) {
    mpz_class prod = 1;
    for (int i = 0; i < len; i++) {
      prod *= start;
      if (i + 1 < len)
        start = nextAccepted(start);
    }
    return prod;
  }
  void checkOverlappingBands(const ProductBand &a, const ProductBand &b) {
    ++overlaps;
    auto aa = windowFingerprints(a);
    auto bb = windowFingerprints(b);
    for (auto [x, i] : aa)
      for (auto [y, j] : bb) {
        ++hashChecks;
        if (x == y) {
          ++equalHashes;
          if (exactProduct(i, a.length) == exactProduct(j, b.length)) {
            printf("DUPLICATE starts=%d,%d lengths=%d,%d centre=%d,%d\n", i, j, a.length, b.length,
                   a.centre, b.centre);
            fflush(stdout);
            exit(2);
          }
        }
      }
  }
  void run(int pmin, int pmax) {
    clock_t t = clock();
    for (int p = max(2, pmin); p <= min(limit / 2, pmax); p++) {
      if (largestPrimeFactor(p) != p)
        continue;
      bands.clear();
      for (int x = p + p; x <= limit; x += p) {
        if (!isOmitted(x) && (int64_t(p) * p > limit || largestPrimeFactor(x / p) <= p))
          addCentreBands(p, x, ~Word(0));
        if (limit - x < p)
          break;
      }
      if (bands.empty())
        continue;
      Word upper = 0;
      for (auto &b : bands)
        upper = max(upper, b.upper);
      addCentreBands(p, p, upper);
      bandCount += bands.size();
      sort(bands.begin(), bands.end(),
           [](const ProductBand &a, const ProductBand &b) { return a.lower < b.lower; });
      vector<ProductBand> active;
      for (const ProductBand &b : bands) {
        // Retain every closed interval touching the current lower endpoint.
        // Equal-length products have strictly increasing starts.
        int c = 0;
        for (auto &a : active) {
          if (a.upper < b.lower)
            continue;
          if (a.centre != b.centre && a.length != b.length)
            checkOverlappingBands(a, b);
          active[c++] = a;
        }
        active.resize(c);
        active.push_back(b);
      }
    }
    printf("p [%d,%d] centers %" PRIu64 " bands %" PRIu64 " overlaps %" PRIu64 " hashpairs %" PRIu64
           " matchedhash %" PRIu64 " "
           "seconds %.3f\n",
           pmin, pmax, centreCount, bandCount, overlaps, hashChecks, equalHashes,
           (clock() - t) / (double)CLOCKS_PER_SEC);
  }
};
int main(int argc, char **argv) {
  try {
    if (argc > 4)
      throw invalid_argument("usage: verify [limit [prime_min [prime_max]]]");
    int limit = argc > 1 ? stoi(argv[1]) : 1000032642;
    if (limit < 716 || limit > 1000032642)
      throw invalid_argument("limit must be in [716,1000032642]");
    int pmin = argc > 2 ? stoi(argv[2]) : 2, pmax = argc > 3 ? stoi(argv[3]) : limit / 2;
    if (pmin < 2 || pmax < pmin || pmax > limit / 2)
      throw invalid_argument("invalid prime range");
    ProductVerifier verifier(limit);
    verifier.run(pmin, pmax);
  } catch (const exception &e) {
    fprintf(stderr, "%s\n", e.what());
    return 1;
  }
}
